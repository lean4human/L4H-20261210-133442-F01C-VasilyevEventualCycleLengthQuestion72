import ActualCore
import LCM296

namespace EffectiveCauchy

noncomputable def ratioBase : ℝ := (3551*3575:ℝ)*(12/19)^2/625

theorem ratioBase_pos : 0< ratioBase := by norm_num [ratioBase]

theorem squared_growth_margin : ((74:ℝ)/25)^2*2*ratioBase<(377:ℝ)^2 := by
  norm_num [ratioBase]

noncomputable def clearedTaylorCoefficient (k : ℕ) : ℂ :=
  ((70*EffectiveLCM.Rational296.regularizedDenominator (2*k)*2^k:ℕ):ℂ)*
    taylorCoefficient k

theorem norm_cleared_eq (k : ℕ) :
    ‖clearedTaylorCoefficient k‖=(70:ℝ)*
      (EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*(2:ℝ)^k*
        ‖taylorCoefficient k‖ := by
  unfold clearedTaylorCoefficient
  rw [norm_mul,Complex.norm_natCast]
  push_cast
  rfl

theorem actual_cleared_growth (k : ℕ) :
    ‖clearedTaylorCoefficient k‖≤(14/9:ℝ)*(377:ℝ)^(2*k) := by
  have hd := (EffectiveLCM.Rational296.regularized_real_bounds (2*k)).1
  have ht : ‖taylorCoefficient k‖≤(1/45:ℝ)*ratioBase^k := taylor_bound_rational k
  calc
    ‖clearedTaylorCoefficient k‖=(70:ℝ)*
        (EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*(2:ℝ)^k*
          ‖taylorCoefficient k‖ := norm_cleared_eq k
    _≤70*((74:ℝ)/25)^(2*k)*(2:ℝ)^k*((1/45:ℝ)*ratioBase^k) := by
      gcongr
    _=(14/9:ℝ)*((((74:ℝ)/25)^2)*2*ratioBase)^k := by
      simp only [mul_pow,pow_mul]
      ring
    _≤(14/9:ℝ)*((377:ℝ)^2)^k := by
      gcongr
      · have hp := ratioBase_pos
        positivity
      · exact squared_growth_margin.le
    _=(14/9:ℝ)*(377:ℝ)^(2*k) := by rw [pow_mul]

theorem actual_cleared_growth_two (k : ℕ) :
    ‖clearedTaylorCoefficient k‖≤2*(377:ℝ)^(2*k) := by
  have h := actual_cleared_growth k
  have hp : (0:ℝ)≤(377:ℝ)^(2*k) := by positivity
  nlinarith only [h,hp]

theorem cleared_re_eq (k : ℕ) :
    (clearedTaylorCoefficient k).re=(70:ℝ)*
      (EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*(2:ℝ)^k*
        (taylorCoefficient k).re := by
  simp only [clearedTaylorCoefficient,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  push_cast
  rfl

theorem actual_real_cleared_growth (k : ℕ) :
    |(clearedTaylorCoefficient k).re|≤(14/9:ℝ)*(377:ℝ)^(2*k) :=
  (Complex.abs_re_le_norm _).trans (actual_cleared_growth k)

end EffectiveCauchy

