import Mathlib
import MobiusCircle

namespace EffectiveCauchy
open Complex

noncomputable def quad (c : ℝ) (z : ℂ) : ℂ := z^2-70*z+(c:ℂ)

noncomputable def core (k : ℕ) (z : ℂ) : ℂ :=
  (quad 1176 z)^k*(quad 1200 z)^k*
    ((z-35)/(70-z))^(2*k)/(70-z)

noncomputable def taylorCoefficient (k : ℕ) : ℂ :=
  iteratedDeriv (2*k) (core k) 0 / ((2*k).factorial:ℂ)

theorem core_eq_original (k : ℕ) (z : ℂ) (hz : (70:ℂ)-z≠0) :
    core k z=((quad 1176 z)*(quad 1200 z)*(z-35)^2)^k/(70-z)^(2*k+1) := by
  have hp : ((quad 1176 z)*(quad 1200 z)*(z-35)^2)^k=
      (quad 1176 z)^k*(quad 1200 z)^k*(z-35)^(2*k) := by
    simp only [mul_pow,pow_mul]
  unfold core
  rw [hp,pow_succ,div_pow]
  field_simp

theorem denom_ne_zero_on_closedBall (z : ℂ) (hz : z∈Metric.closedBall (0:ℂ) 25) :
    (70:ℂ)-z≠0 := by
  have hn : ‖z‖≤25 := by
    change dist z (0:ℂ)≤25 at hz
    simpa only [dist_zero_right] using hz
  intro h
  have he : z=(70:ℂ) := (sub_eq_zero.mp h).symm
  rw [he] at hn
  norm_num at hn

theorem core_differentiableAt (k : ℕ) (z : ℂ) (hz : (70:ℂ)-z≠0) :
    DifferentiableAt ℂ (core k) z := by
  unfold core quad
  fun_prop (disch := aesop)

theorem core_diffContOnCl (k : ℕ) : DiffContOnCl ℂ (core k) (Metric.ball (0:ℂ) 25) := by
  have h : DifferentiableOn ℂ (core k) (Metric.closedBall (0:ℂ) 25) := by
    intro z hz
    exact (core_differentiableAt k z (denom_ne_zero_on_closedBall z hz)).differentiableWithinAt
  exact h.diffContOnCl_ball (by intro z hz;exact hz)

theorem norm_quad25 (c : ℝ) (hc : 0≤ c) (z : ℂ) (hz : ‖z‖=25) :
    ‖quad c z‖≤2375+c := by
  calc
    ‖quad c z‖≤‖z^2-70*z‖+‖(c:ℂ)‖ := norm_add_le _ _
    _≤(‖z^2‖+‖(70:ℂ)*z‖)+‖(c:ℂ)‖ := by
      gcongr
      exact norm_sub_le _ _
    _=2375+c := by norm_num [norm_pow,norm_mul,hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]

theorem denominator_norm25 (z : ℂ) (hz : ‖z‖=25) : 45≤‖(70:ℂ)-z‖ := by
  have h := norm_sub_norm_le (70:ℂ) z
  norm_num [hz] at h
  exact h

theorem mobius_norm25 (z : ℂ) (hz : ‖z‖=25) :
    ‖(z-35)/(70-z)‖≤(12/19:ℝ) := by
  have h := RhinEnhancement.AuditMobius.radius25_ratio z hz
  rw [norm_sub_rev z (70:ℂ)] at h
  rw [norm_div]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<45) (denominator_norm25 z hz))).mpr
  exact h

noncomputable def sphereBound (k : ℕ) : ℝ :=
  (3551:ℝ)^k*3575^k*(12/19)^(2*k)/45

theorem core_sphere_bound (k : ℕ) (z : ℂ) (hz : ‖z‖=25) :
    ‖core k z‖≤ sphereBound k := by
  have h1 : ‖quad 1176 z‖≤3551 := by
    have h := norm_quad25 1176 (by norm_num) z hz
    norm_num at h
    exact h
  have h2 : ‖quad 1200 z‖≤3575 := by
    have h := norm_quad25 1200 (by norm_num) z hz
    norm_num at h
    exact h
  have h3 := mobius_norm25 z hz
  have hd := denominator_norm25 z hz
  have hnum : ‖quad 1176 z‖^k*‖quad 1200 z‖^k*‖(z-35)/(70-z)‖^(2*k)≤
      (3551:ℝ)^k*3575^k*(12/19)^(2*k) := by gcongr
  calc
    ‖core k z‖=(‖quad 1176 z‖^k*‖quad 1200 z‖^k*‖(z-35)/(70-z)‖^(2*k))/‖70-z‖ := by
      simp only [core,norm_div,norm_mul,norm_pow]
    _≤((3551:ℝ)^k*3575^k*(12/19)^(2*k))/‖70-z‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _≤ sphereBound k := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hd

theorem actual_iteratedDeriv_bound (k : ℕ) :
    ‖iteratedDeriv (2*k) (core k) 0‖≤
      ((2*k).factorial:ℝ)*sphereBound k/(25:ℝ)^(2*k) := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (2*k) (by norm_num : (0:ℝ)<25) (core_diffContOnCl k)
  intro z hz
  have hn : ‖z‖=25 := by
    change dist z (0:ℂ)=25 at hz
    simpa only [dist_zero_right] using hz
  exact core_sphere_bound k z hn

theorem actual_taylor_bound (k : ℕ) :
    ‖taylorCoefficient k‖≤ sphereBound k/(25:ℝ)^(2*k) := by
  have h := actual_iteratedDeriv_bound k
  have hf : (0:ℝ)<((2*k).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (2*k)
  simp only [taylorCoefficient,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hf).mpr
  calc
    _≤((2*k).factorial:ℝ)*sphereBound k/(25:ℝ)^(2*k) := h
    _=_ := by ring

theorem taylor_bound_rational (k : ℕ) :
    ‖taylorCoefficient k‖≤(1/45:ℝ)*
      ((3551*3575:ℝ)*(12/19)^2/625)^k := by
  have h := actual_taylor_bound k
  let A : ℝ := (3551*3575:ℝ)*(12/19)^2
  have hn : (3551:ℝ)^k*3575^k*(12/19)^(2*k)=A^k := by
    simp only [A,mul_pow,pow_mul]
  have h25 : (25:ℝ)^(2*k)=(625:ℝ)^k := by
    rw [pow_mul]
    norm_num
  have he : sphereBound k/(25:ℝ)^(2*k)=(1/45:ℝ)*
      ((3551*3575:ℝ)*(12/19)^2/625)^k := by
    calc
      _=(A^k/45)/(625:ℝ)^k := by rw [sphereBound,hn,h25]
      _=(1/45:ℝ)*(A^k/(625:ℝ)^k) := by ring
      _=(1/45:ℝ)*(A/625)^k := congrArg (fun x : ℝ => (1/45:ℝ)*x)
        (div_pow A (625:ℝ) k).symm
      _=_ := rfl
  simpa only [he] using h

theorem real_taylor_bound (k : ℕ) :
    |(taylorCoefficient k).re|≤(1/45:ℝ)*
      ((3551*3575:ℝ)*(12/19)^2/625)^k :=
  (Complex.abs_re_le_norm _).trans (taylor_bound_rational k)

end EffectiveCauchy

