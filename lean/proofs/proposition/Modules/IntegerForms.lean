import IntegerConstants

open scoped Polynomial
open ActualCoreSeeds ActualCoreMoments RhinEnhancement.CoefficientClearing
open Set
namespace ActualPFIntegration

theorem actual_integer_forms (k D : ℕ) (P : ℤ[X])
    (hdeg : P.natDegree<2*k)
    (hD : ∀ j<2*k, j+1∣D)
    (hPF : ∀ z∈Icc (0:ℝ) 7,
      innerBase z^k*weight z=partialFractionValue k P z) :
    ∃ r p₁ p₂ : ℤ,
      (70*(D:ℝ)*2^k)*(poleCoefficient k 1:ℝ)=(r:ℝ) ∧
      (70*(D:ℝ)*2^k)*innerMoment k=
        (r:ℝ)*Real.log ((4:ℝ)/3)-(p₁:ℝ) ∧
      (-1:ℝ)^k*((70*(D:ℝ)*2^k)*outerMoment k)=
        (r:ℝ)*Real.log ((9:ℝ)/8)-(p₂:ℝ) := by
  obtain ⟨r,hr⟩ := common_log_integer k D
  obtain ⟨z₀,h₀⟩ := constant_part_integer k D P 0 (by norm_num)
    (by norm_num) (by norm_num) hD
  obtain ⟨z₅,h₅⟩ := constant_part_integer k D P 5 (by norm_num)
    (by norm_num) (by norm_num) hD
  obtain ⟨z₇,h₇⟩ := constant_part_integer k D P 7 (by norm_num)
    (by norm_num) (by norm_num) hD
  have hrR : (70*(D:ℝ)*2^k)*(poleCoefficient k 1:ℝ)=(r:ℝ) := by exact_mod_cast hr
  have h₀R : (70*(D:ℝ)*2^k)*(constantPart k P 0:ℝ)=(z₀:ℝ) := by exact_mod_cast h₀
  have h₅R : (70*(D:ℝ)*2^k)*(constantPart k P 5:ℝ)=(z₅:ℝ) := by exact_mod_cast h₅
  have h₇R : (70*(D:ℝ)*2^k)*(constantPart k P 7:ℝ)=(z₇:ℝ) := by exact_mod_cast h₇
  have hs₀ := primitive_split k P 0 (by norm_num)
  have hs₅ := primitive_split k P 5 (by norm_num)
  have hs₇ := primitive_split k P 7 (by norm_num)
  norm_num only at hs₀ hs₅ hs₇
  refine ⟨r,z₀-z₅,z₅-z₇,hrR,?_,?_⟩
  · rw [actual_inner_FTC k P hdeg hPF,hs₅,hs₀,logRatio_five,logRatio_zero]
    calc
      _=((70*(D:ℝ)*2^k)*(poleCoefficient k 1:ℝ))*Real.log ((4:ℝ)/3)+
          (70*(D:ℝ)*2^k)*(constantPart k P 5:ℝ)-
          (70*(D:ℝ)*2^k)*(constantPart k P 0:ℝ) := by ring
      _=_ := by rw [hrR,h₅R,h₀R];push_cast;ring
  · rw [show (-1:ℝ)^k*((70*(D:ℝ)*2^k)*outerMoment k)=
      (70*(D:ℝ)*2^k)*((-1:ℝ)^k*outerMoment k) by ring,
      actual_outer_FTC k P hdeg hPF,hs₇,hs₅]
    calc
      _=((70*(D:ℝ)*2^k)*(poleCoefficient k 1:ℝ))*(logRatio 7-logRatio 5)+
          (70*(D:ℝ)*2^k)*(constantPart k P 7:ℝ)-
          (70*(D:ℝ)*2^k)*(constantPart k P 5:ℝ) := by ring
      _=_ := by rw [hrR,logRatio_difference,h₇R,h₅R];push_cast;ring

theorem actual_regularized_integer_forms (k : ℕ) (P : ℤ[X])
    (hdeg : P.natDegree<2*k)
    (hPF : ∀ z∈Icc (0:ℝ) 7,
      innerBase z^k*weight z=partialFractionValue k P z) :
    ∃ r p₁ p₂ : ℤ,
      (70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*
        (poleCoefficient k 1:ℝ)=(r:ℝ) ∧
      (70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*innerMoment k=
        (r:ℝ)*Real.log ((4:ℝ)/3)-(p₁:ℝ) ∧
      (-1:ℝ)^k*((70*(EffectiveLCM.Rational296.regularizedDenominator (2*k):ℝ)*2^k)*outerMoment k)=
        (r:ℝ)*Real.log ((9:ℝ)/8)-(p₂:ℝ) := by
  apply actual_integer_forms k _ P hdeg
  · intro j hj
    exact EffectiveLCM.Rational296.denominator_dvd_regularized (by omega) (by omega)
  · exact hPF

end ActualPFIntegration
