import DerivativeBridge
import CoefficientBridge

namespace EffectiveCauchy.TaylorDivisibility
open scoped Polynomial BigOperators Topology
open Polynomial

noncomputable def quotient (P : ℂ[X]) (m : ℕ) (z : ℂ) : ℂ :=
  P.eval z/(70-z)^(m+1)

noncomputable def truncation (P : ℂ[X]) (m n : ℕ) : ℂ[X] :=
  ∑ j∈Finset.range (n+1), monomial j (iteratedDeriv j (quotient P m) 0/(j.factorial:ℂ))

theorem truncation_natDegree (P : ℂ[X]) (m n : ℕ) :
    (truncation P m n).natDegree≤n := by
  unfold truncation
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_monomial_le _).trans
  simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj

theorem truncation_coeff (P : ℂ[X]) (m n j : ℕ) (hj : j≤n) :
    (truncation P m n).coeff j=iteratedDeriv j (quotient P m) 0/(j.factorial:ℂ) := by
  simp only [truncation,finset_sum_coeff,coeff_monomial]
  simp only [Finset.sum_ite_eq',Finset.mem_range,show j<n+1 by omega,ite_true]

theorem truncation_derivative (P : ℂ[X]) (m n j : ℕ) (hj : j≤n) :
    iteratedDeriv j (fun z => (truncation P m n).eval z) 0=
      iteratedDeriv j (quotient P m) 0 := by
  rw [DerivativeBridge.iterated_poly_zero,truncation_coeff P m n j hj]
  have hj0 : (j.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp

theorem quotient_contDiffAt (P : ℂ[X]) (m j : ℕ) :
    ContDiffAt ℂ j (quotient P m) 0 := by
  have hp : ContDiffAt ℂ j (fun z => P.eval z) 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (P.contDiff_aeval (𝕜:=ℂ) j).contDiffAt
  unfold quotient
  fun_prop (disch := norm_num)

theorem quotient_mul_denominator_eventually (P : ℂ[X]) (m : ℕ) :
    (fun z => quotient P m z*(70-z)^(m+1))=ᶠ[𝓝 (0:ℂ)] (fun z => P.eval z) := by
  filter_upwards [eventually_ne_nhds (by norm_num : (0:ℂ)≠70)] with z hz
  have hd : (70:ℂ)-z≠0 := by
    intro h
    exact hz (sub_eq_zero.mp h).symm
  simp only [quotient,div_mul_cancel₀ _ (pow_ne_zero _ hd)]

theorem truncation_product_derivative (P : ℂ[X]) (m n j : ℕ) (hj : j≤n) :
    iteratedDeriv j (fun z => (truncation P m n).eval z*(70-z)^(m+1)) 0=
      iteratedDeriv j (fun z => P.eval z) 0 := by
  have ha : ContDiffAt ℂ j (fun z => (truncation P m n).eval z) 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      ((truncation P m n).contDiff_aeval (𝕜:=ℂ) j).contDiffAt
  have hd : ContDiffAt ℂ j (fun z : ℂ => (70-z)^(m+1)) 0 := by fun_prop
  calc
    _=iteratedDeriv j (fun z => quotient P m z*(70-z)^(m+1)) 0 := by
      rw [iteratedDeriv_fun_mul ha hd,iteratedDeriv_fun_mul (quotient_contDiffAt P m j) hd]
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i≤n := by
        have hij : i≤j := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi
        omega
      rw [truncation_derivative P m n i hin]
    _=_ := (quotient_mul_denominator_eventually P m).iteratedDeriv_eq j

theorem X_pow_dvd_taylor_remainder (P : ℂ[X]) (m n : ℕ) :
    (X:ℂ[X])^(n+1) ∣ P-truncation P m n*(C 70-X)^(m+1) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hjn : j≤n := by omega
  have hpoly : iteratedDeriv j
      (fun z => (truncation P m n*(C 70-X)^(m+1)).eval z) 0=
      iteratedDeriv j (fun z => P.eval z) 0 := by
    simpa only [eval_mul,eval_pow,eval_sub,eval_C,eval_X] using
      truncation_product_derivative P m n j hjn
  rw [DerivativeBridge.iterated_poly_zero,DerivativeBridge.iterated_poly_zero] at hpoly
  have hj0 : (j.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hc := mul_left_cancel₀ hj0 hpoly
  simp only [coeff_sub,hc,sub_self]

end EffectiveCauchy.TaylorDivisibility

