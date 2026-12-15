import Mathlib
import Q281L.DGeneral

/-! Native complex-norm ingredient for the improved Cauchy circle bound.
No contour integral, logarithmic measure or height threshold is proved here. -/
namespace RhinEnhancement.AuditMobius

theorem norm_sub_real_sq (z : ℂ) (a : ℝ) :
    ‖z-(a:ℂ)‖^2 = ‖z‖^2-2*a*z.re+a^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  ring

theorem circle_cross_identity (rho t : ℝ) :
    (rho+35)^2*(rho^2-140*t+4900)-
      (rho+70)^2*(rho^2-70*t+1225) =
      70*(2450-rho^2)*(t+rho) := by ring

theorem circle_cross_sq (z : ℂ) (rho : ℝ)
    (hnorm : ‖z‖=rho) (hr : rho^2≤2450) :
    (rho+70)^2*‖z-(35:ℂ)‖^2 ≤
      (rho+35)^2*‖z-(70:ℂ)‖^2 := by
  have ht : 0≤z.re+rho := by
    have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
    rw [hnorm] at h
    linarith
  have hp : 0≤70*(2450-rho^2)*(z.re+rho) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)) ht
  have heq :
      (rho+35)^2*‖z-(70:ℂ)‖^2-
      (rho+70)^2*‖z-(35:ℂ)‖^2 =
      70*(2450-rho^2)*(z.re+rho) := by
    have h70 : ‖z-(70:ℂ)‖^2 = ‖z‖^2-2*70*z.re+70^2 := by
      simpa using norm_sub_real_sq z (70:ℝ)
    have h35 : ‖z-(35:ℂ)‖^2 = ‖z‖^2-2*35*z.re+35^2 := by
      simpa using norm_sub_real_sq z (35:ℝ)
    rw [h70,h35,hnorm]
    ring
  linarith

theorem circle_cross_norm (z : ℂ) (rho : ℝ)
    (hr0 : 0≤rho) (hnorm : ‖z‖=rho) (hr : rho^2≤2450) :
    (rho+70)*‖z-(35:ℂ)‖ ≤
      (rho+35)*‖z-(70:ℂ)‖ := by
  have ha : 0≤(rho+70)*‖z-(35:ℂ)‖ := by positivity
  have hb : 0≤(rho+35)*‖z-(70:ℂ)‖ := by positivity
  have hs : ((rho+70)*‖z-(35:ℂ)‖)^2 ≤
      ((rho+35)*‖z-(70:ℂ)‖)^2 := by
    simpa only [mul_pow] using circle_cross_sq z rho hnorm hr
  exact (sq_le_sq₀ ha hb).mp hs

theorem radius25_ratio (z : ℂ) (hz : ‖z‖=25) :
    ‖z-(35:ℂ)‖ ≤ (12/19:ℝ)*‖z-(70:ℂ)‖ := by
  have h := circle_cross_norm z 25 (by norm_num) hz (by norm_num)
  norm_num at h
  linarith

theorem improved_cauchy_base :
    4*Real.sqrt (2*(3551*3575*3600:ℝ))/2375<510 := by
  have hu : Real.sqrt (2*(3551*3575*3600:ℝ)) < (605625:ℝ)/2 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<(605625:ℝ)/2)).mpr
    norm_num
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2375)]
  norm_num at hu ⊢
  linarith

theorem improved_error_base :
    4*Real.sqrt ((2:ℝ)/251)<3571/10000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤(2:ℝ)/251)
  have hn := Real.sqrt_nonneg ((2:ℝ)/251)
  nlinarith

theorem cauchy_base_three :
    3*Real.sqrt (2*(3551*3575*3600:ℝ))/2375<382 := by
  have hu : Real.sqrt (2*(3551*3575*3600:ℝ)) < (907250:ℝ)/3 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<(907250:ℝ)/3)).mpr
    norm_num
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2375)]
  norm_num at hu ⊢
  linarith

theorem error_base_three :
    3*Real.sqrt ((2:ℝ)/251)<2679/10000 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤(2:ℝ)/251)
  have hn := Real.sqrt_nonneg ((2:ℝ)/251)
  nlinarith

end RhinEnhancement.AuditMobius
