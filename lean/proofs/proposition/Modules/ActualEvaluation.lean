import ActualPartialFractions
import CoreMoments
import LaurentEvaluation

noncomputable section
namespace ActualPartialFractions
open Polynomial
open scoped BigOperators

theorem actual_rational_decomposition (k : ℕ) (x : ℂ) (hx : x≠0) (hy : 70-x≠0) :
    (N k).eval x/(x^(m k)*(70-x)^(m k))=
      ((integerPart k).map (Int.castRingHom ℂ)).eval x+
      (A k).eval x/x^(m k)+(A k).eval (70-x)/(70-x)^(m k) := by
  have h := congrArg (fun P : ℂ[X] => P.eval x) (actual_polynomial_identity k)
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_comp,eval_sub,eval_C,B,denom] at h
  field_simp
  linear_combination h

theorem ofReal_integer_aeval (P : ℤ[X]) (x : ℝ) :
    ((aeval x P : ℝ) : ℂ)=(P.map (Int.castRingHom ℂ)).eval (x:ℂ) := by
  simp only [aeval_def,eval_map,eval₂_eq_sum_range]
  push_cast
  rfl

theorem actual_centered_quotient (k : ℕ) (z : ℝ) :
    ((ActualCoreMoments.innerBase z^k*ActualCoreMoments.weight z:ℝ):ℂ)=
      (N k).eval (35+(z:ℂ))/((35+(z:ℂ))^(m k)*(35-(z:ℂ))^(m k)) := by
  rw [N,EffectiveCauchy.integerNumerator_eval]
  simp only [EffectiveCauchy.quad,ActualCoreMoments.innerBase,ActualCoreMoments.weight,
    CollatzCoarseCore.g,CollatzCoarseCore.N,CollatzCoarseCore.D,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_one]
  push_cast
  have hq1 : ((35+(z:ℂ))^2-70*(35+(z:ℂ))+1176)=(z:ℂ)^2-49 := by ring
  have hq2 : ((35+(z:ℂ))^2-70*(35+(z:ℂ))+1200)=(z:ℂ)^2-25 := by ring
  have hq3 : ((35+(z:ℂ))-35)^2=(z:ℂ)^2 := by ring
  rw [hq1,hq2,hq3]
  have hd : (35+(z:ℂ))^(m k)*(35-(z:ℂ))^(m k)=
      (1225-(z:ℂ)^2)^(2*k+1) := by
    rw [←mul_pow]
    congr 1
    ring
  rw [hd]
  rw [div_pow,pow_add,pow_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

noncomputable def centeredPF (k : ℕ) (z : ℝ) : ℝ :=
  aeval (35+z) (integerPart k)+
  (RhinEnhancement.CoefficientClearing.poleCoefficient k 1:ℝ)*
    ((35+z)⁻¹+(35-z)⁻¹)+
  ∑ j∈Finset.range (2*k),
    (RhinEnhancement.CoefficientClearing.poleCoefficient k (j+2):ℝ)*
      (((35+z)^(j+2))⁻¹+((35-z)^(j+2))⁻¹)

theorem actual_centered_partial_fractions (k : ℕ) (z : ℝ)
    (hz : z∈Set.Icc (0:ℝ) 7) :
    ActualCoreMoments.innerBase z^k*ActualCoreMoments.weight z=centeredPF k z := by
  have hpR : 35+z≠0 := by linarith [hz.1]
  have hmR : 35-z≠0 := by linarith [hz.2]
  have hp : 35+(z:ℂ)≠0 := by exact_mod_cast hpR
  have hm : (70:ℂ)-(35+(z:ℂ))≠0 := by
    have h : (70:ℂ)-(35+(z:ℂ))=35-(z:ℂ) := by ring
    rw [h]
    exact_mod_cast hmR
  have hdecomp := actual_rational_decomposition k (35+(z:ℂ)) hp hm
  have hpair := EffectiveCauchy.LaurentEvaluation.canonical_pair_eq_first_add_tail
    k (35+(z:ℂ)) hp hm
  have hsub : (70:ℂ)-(35+(z:ℂ))=35-(z:ℂ) := by ring
  rw [hsub] at hdecomp hpair
  have hc : ((ActualCoreMoments.innerBase z^k*ActualCoreMoments.weight z:ℝ):ℂ)=
      ((integerPart k).map (Int.castRingHom ℂ)).eval (35+(z:ℂ))+
      ((A k).eval (35+(z:ℂ))/(35+(z:ℂ))^(m k)+
       (A k).eval (35-(z:ℂ))/(35-(z:ℂ))^(m k)) := by
    rw [actual_centered_quotient,hdecomp]
    ring
  change _ at hc
  change _+_=_ at hpair
  rw [show (A k).eval (35+(z:ℂ))/(35+(z:ℂ))^(m k)+
      (A k).eval (35-(z:ℂ))/(35-(z:ℂ))^(m k)=_ from hpair] at hc
  apply Complex.ofReal_injective
  rw [hc]
  dsimp [centeredPF,EffectiveCauchy.LaurentEvaluation.A]
  push_cast
  rw [ofReal_integer_aeval]
  push_cast
  ring


end ActualPartialFractions
