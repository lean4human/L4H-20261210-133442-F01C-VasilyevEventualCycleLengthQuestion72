import ActualTail
import BasisPhase
import Assembly4

noncomputable section
namespace Global4480
open BasisPhase

theorem actual_tail (p a b : ℤ) (hH : 10^800≤height a b) :
    (height a b:ℝ)^(-ExplicitTail4480.alpha)<
      |(p:ℝ)+(a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3| := by
  have hcut : (10000:ℕ)<10^800 := by decide +kernel
  have hlarge : 10000<height a b := lt_of_lt_of_le hcut hH
  have hQ : 2000<(height (first a b) (second a b):ℝ) := by
    exact_mod_cast transformed_height_large_strict a b hlarge
  have h := actual_tail_of_phase p (first a b) (second a b)
    (height a b:ℝ) (height (first a b) (second a b):ℝ)
    (parityBase (first a b) (second a b)) (by exact_mod_cast hH) hQ
    (transformed_height_real_le a b) (height_real_eq _ _)
    (parityBase_cases _ _) (actual_weighted_phase _ _)
  have hlog := logarithm_basis a b
  have hfull : (p:ℝ)+(a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3=
      (p:ℝ)+(first a b:ℝ)*Real.log ((4:ℝ)/3)+(second a b:ℝ)*Real.log ((9:ℝ)/8) := by
    linear_combination hlog
  simpa only [←hfull] using h

/-- Explicit, unconditional all-height three-number logarithmic lower bound.
The integer free coefficient is arbitrary and is not part of the height. -/
theorem logarithm_lower_bound (p a b : ℤ) (hH : 2≤ max a.natAbs b.natAbs) :
    ((max a.natAbs b.natAbs:ℕ):ℝ)^(-(112/25:ℝ))≤
      |(p:ℝ)+(a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3| := by
  change (height a b:ℝ)^(-ExplicitTail4480.alpha)≤_
  apply ExplicitTail4480.global4480_nat_height (height a b)
    ((p:ℝ)+(a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3) hH
  · intro hh
    exact FiniteInhomogeneous.Assembly4.height_two_bound p a b hh
  · intro hh
    exact FiniteInhomogeneous.Assembly4.height_three_bound p a b hh
  · intro hlo hcut
    have hh := FiniteInhomogeneous.Assembly4.finite_inhomogeneous_800 p a b hlo hcut
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    simpa only [Real.rpow_ofNat,one_div] using hh
  · intro htail
    exact le_of_lt (actual_tail p a b htail)

theorem homogeneous_lower_bound (a b : ℤ) (hH : 2≤ max a.natAbs b.natAbs) :
    ((max a.natAbs b.natAbs:ℕ):ℝ)^(-(112/25:ℝ))≤
      |(a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3| := by
  simpa only [Int.cast_zero,zero_add] using logarithm_lower_bound 0 a b hH

end Global4480
