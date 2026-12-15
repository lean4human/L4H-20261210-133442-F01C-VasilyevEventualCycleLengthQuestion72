import IntegerForms
import ActualEvaluation
import CoefficientBridge

open scoped Polynomial
open ActualCoreMoments RhinEnhancement.CoefficientClearing
namespace ActualIntegerForms

theorem centeredPF_eq (k : ℕ) (z : ℝ) :
    ActualPartialFractions.centeredPF k z=
      ActualPFIntegration.partialFractionValue k (ActualPartialFractions.integerPart k) z := rfl

theorem actual_regularized_forms (k : ℕ) (hk : 1≤k) :
    ∃ r p₁ p₂ : ℤ,
      (70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*
        (poleCoefficient k 1:ℝ)=(r:ℝ) ∧
      (70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*innerMoment k=
        (r:ℝ)*Real.log ((4:ℝ)/3)-(p₁:ℝ) ∧
      (-1:ℝ)^k*((70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*outerMoment k)=
        (r:ℝ)*Real.log ((9:ℝ)/8)-(p₂:ℝ) := by
  apply ActualPFIntegration.actual_regularized_integer_forms k (ActualPartialFractions.integerPart k)
    (ActualPartialFractions.integerPart_natDegree_lt k hk)
  intro z hz
  rw [←centeredPF_eq]
  exact ActualPartialFractions.actual_centered_partial_fractions k z hz

theorem actual_regularized_forms_with_growth (k : ℕ) (hk : 1≤k) :
    ∃ r p₁ p₂ : ℤ,
      (70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*
        (poleCoefficient k 1:ℝ)=(r:ℝ) ∧
      (70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*innerMoment k=
        (r:ℝ)*Real.log ((4:ℝ)/3)-(p₁:ℝ) ∧
      (-1:ℝ)^k*((70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*outerMoment k)=
        (r:ℝ)*Real.log ((9:ℝ)/8)-(p₂:ℝ) ∧
      |(r:ℝ)|≤(14/9:ℝ)*(377:ℝ)^(2*k) := by
  obtain ⟨r,p₁,p₂,hr,h₁,h₂⟩ := actual_regularized_forms k hk
  refine ⟨r,p₁,p₂,hr,h₁,h₂,?_⟩
  have h := EffectiveCauchy.actual_real_cleared_growth k
  have heq : (EffectiveCauchy.clearedTaylorCoefficient k).re=(r:ℝ) := by
    rw [EffectiveCauchy.cleared_re_eq,EffectiveCauchy.actual_taylor_eq_poleCoefficient]
    simpa using hr
  simpa only [heq] using h

end ActualIntegerForms
