import DerivativeBridge
import ClearedGrowth
import ScaledCoefficients

namespace EffectiveCauchy
open scoped Polynomial BigOperators

private noncomputable abbrev arithmeticCore := RhinEnhancement.CoefficientClearing.core

noncomputable def integerNumerator (k : ℕ) : ℂ[X] :=
  (arithmeticCore^k).map (Int.castRingHom ℂ)

theorem integerNumerator_eval (k : ℕ) (z : ℂ) :
    (integerNumerator k).eval z=((quad 1176 z)*(quad 1200 z)*(z-35)^2)^k := by
  simp [integerNumerator,arithmeticCore,RhinEnhancement.CoefficientClearing.core,quad]
  congr 2
  ring

theorem actual_core_eq_polynomial_quotient (k : ℕ) :
    core k=fun z => (integerNumerator k).eval z/(70-z)^(2*k+1) := by
  funext z
  rw [integerNumerator_eval]
  by_cases hz : (70:ℂ)-z=0
  · have he : z=(70:ℂ) := (sub_eq_zero.mp hz).symm
    subst z
    simp [core]
  · exact core_eq_original k z hz

theorem integerNumerator_coeff (k j : ℕ) :
    (integerNumerator k).coeff j=((arithmeticCore^k).coeff j:ℂ) := by
  simp only [integerNumerator,Polynomial.coeff_map,Int.coe_castRingHom]

noncomputable def poleTaylorCoefficient (k l : ℕ) : ℂ :=
  iteratedDeriv (2*k+1-l) (core k) 0/((2*k+1-l).factorial:ℂ)

theorem actual_pole_taylor_eq_poleCoefficient (k l : ℕ) :
    poleTaylorCoefficient k l=(RhinEnhancement.CoefficientClearing.poleCoefficient k l:ℂ) := by
  rw [poleTaylorCoefficient,actual_core_eq_polynomial_quotient,
    DerivativeBridge.polynomial_quotient_taylor]
  simp only [RhinEnhancement.CoefficientClearing.poleCoefficient,integerNumerator_coeff]
  push_cast
  rfl

theorem actual_pole_taylor_integer_normalization (k l : ℕ)
    (hl1 : 1≤l) (hl : l≤2*k+1) :
    ∃ z : ℤ, (70:ℂ)*2^k*poleTaylorCoefficient k l/(840:ℂ)^(l-1)=(z:ℂ) := by
  obtain ⟨z,hz⟩ := RhinEnhancement.CoefficientClearing.pole_coefficient_has_integer_normalization k l hl1 hl
  refine ⟨z,?_⟩
  rw [actual_pole_taylor_eq_poleCoefficient]
  exact_mod_cast hz

theorem actual_taylor_eq_poleCoefficient (k : ℕ) :
    taylorCoefficient k=(RhinEnhancement.CoefficientClearing.poleCoefficient k 1:ℂ) := by
  rw [taylorCoefficient,actual_core_eq_polynomial_quotient,
    DerivativeBridge.polynomial_quotient_taylor]
  simp only [RhinEnhancement.CoefficientClearing.poleCoefficient,Nat.add_sub_cancel,
    integerNumerator_coeff]
  push_cast
  rfl

theorem actual_taylor_integer_normalization (k : ℕ) :
    ∃ z : ℤ, (70:ℂ)*2^k*taylorCoefficient k=(z:ℂ) := by
  obtain ⟨z,hz⟩ := RhinEnhancement.CoefficientClearing.pole_coefficient_one_integer k
  refine ⟨z,?_⟩
  rw [actual_taylor_eq_poleCoefficient]
  exact_mod_cast hz

theorem actual_cleared_coefficient_integer (k : ℕ) :
    ∃ z : ℤ, clearedTaylorCoefficient k=(z:ℂ) := by
  obtain ⟨z,hz⟩ := actual_taylor_integer_normalization k
  refine ⟨(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℤ)*z,?_⟩
  calc
    clearedTaylorCoefficient k=
        (EffectiveLCM.Rational296.regularizedDenominator (2*k):ℂ)*
          ((70:ℂ)*2^k*taylorCoefficient k) := by
      simp only [clearedTaylorCoefficient]
      push_cast
      ring
    _=_ := by rw [hz];push_cast; rfl

theorem actual_integer_coefficient_growth (k : ℕ) :
    ∃ z : ℤ, clearedTaylorCoefficient k=(z:ℂ) ∧
      |(z:ℝ)|≤(14/9:ℝ)*(377:ℝ)^(2*k) := by
  obtain ⟨z,hz⟩ := actual_cleared_coefficient_integer k
  refine ⟨z,hz,?_⟩
  have h := actual_real_cleared_growth k
  simpa only [hz,Complex.intCast_re] using h

end EffectiveCauchy

