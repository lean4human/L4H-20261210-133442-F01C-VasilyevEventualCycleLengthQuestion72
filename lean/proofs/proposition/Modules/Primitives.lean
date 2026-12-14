import CoreSeeds
import EndpointClearing
import LCM296

open scoped BigOperators Polynomial
open Set ActualCoreSeeds ActualCoreMoments
namespace ActualPFIntegration

noncomputable def polynomialPrimitive (P : ℤ[X]) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (P.coeff j : ℝ)/(j+1) * x^(j+1)

theorem polynomialPrimitive_deriv (P : ℤ[X]) (n : ℕ)
    (hdeg : P.natDegree < n) (z : ℝ) :
    HasDerivAt (fun t => polynomialPrimitive P n (35+t))
      (Polynomial.aeval (35+z) P) z := by
  have h (j : ℕ) : HasDerivAt
      (fun t : ℝ => (P.coeff j : ℝ)/(j+1)*(35+t)^(j+1))
      ((P.coeff j : ℝ)*(35+z)^j) z := by
    refine ((((hasDerivAt_id z).const_add 35).pow (j+1)).const_mul
      ((P.coeff j : ℝ)/(j+1))).congr_deriv (Eq.symm ?_)
    simp only [Nat.add_sub_cancel, mul_one]
    field_simp
    simp only [Nat.cast_add,Nat.cast_one,id_eq]
    ring
  have hh := HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => h j)
  refine hh.congr_deriv (Eq.symm ?_)
  rw [Polynomial.aeval_eq_sum_range' hdeg]
  simp only [Algebra.smul_def]
  rfl

theorem power_ratio (a : ℝ) (ha : a≠0) (j : ℕ) :
    a^j/(a^(j+1))^2=(a^(j+2))⁻¹ := by
  field_simp
  simp only [pow_succ]
  ring

noncomputable def polePrimitive (j : ℕ) (z : ℝ) : ℝ :=
  -(1/(j+1):ℝ)*poleDiff (j+1) z

theorem polePrimitive_deriv (j : ℕ) (z : ℝ)
    (hp : 35+z≠0) (hm : 35-z≠0) :
    HasDerivAt (polePrimitive j)
      (((35+z)^(j+2))⁻¹+((35-z)^(j+2))⁻¹) z := by
  have h := (hasDerivAt_poleDiff (j+1) z hp hm).const_mul (-(1/(j+1):ℝ))
  refine h.congr_deriv (Eq.symm ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [power_ratio _ hp, power_ratio _ hm]
  field_simp

noncomputable def primitive (k : ℕ) (P : ℤ[X]) (z : ℝ) : ℝ :=
  polynomialPrimitive P (2*k) (35+z)+
  (RhinEnhancement.CoefficientClearing.poleCoefficient k 1:ℝ)*logRatio z+
  ∑ j ∈ Finset.range (2*k),
    (RhinEnhancement.CoefficientClearing.poleCoefficient k (j+2):ℝ)*polePrimitive j z

noncomputable def partialFractionValue (k : ℕ) (P : ℤ[X]) (z : ℝ) : ℝ :=
  Polynomial.aeval (35+z) P+
  (RhinEnhancement.CoefficientClearing.poleCoefficient k 1:ℝ)*
    ((35+z)⁻¹+(35-z)⁻¹)+
  ∑ j ∈ Finset.range (2*k),
    (RhinEnhancement.CoefficientClearing.poleCoefficient k (j+2):ℝ)*
      (((35+z)^(j+2))⁻¹+((35-z)^(j+2))⁻¹)

theorem primitive_deriv (k : ℕ) (P : ℤ[X])
    (hdeg : P.natDegree<2*k) (z : ℝ) (hz : z∈Icc (0:ℝ) 7) :
    HasDerivAt (primitive k P) (partialFractionValue k P z) z := by
  have hp : 35+z≠0 := by linarith [hz.1]
  have hm : 35-z≠0 := by linarith [hz.2]
  exact ((polynomialPrimitive_deriv P _ hdeg z).add
    ((hasDerivAt_logRatio z hp hm).const_mul _)).add
    (HasDerivAt.fun_sum (u := Finset.range (2*k))
      (fun j _ => (polePrimitive_deriv j z hp hm).const_mul _))

theorem actual_inner_FTC (k : ℕ) (P : ℤ[X])
    (hdeg : P.natDegree<2*k)
    (hPF : ∀ z∈Icc (0:ℝ) 7,
      innerBase z^k*weight z=partialFractionValue k P z) :
    innerMoment k=primitive k P 5-primitive k P 0 := by
  apply inner_FTC
  intro z hz
  rw [hPF z hz]
  exact primitive_deriv k P hdeg z hz

theorem actual_outer_FTC (k : ℕ) (P : ℤ[X])
    (hdeg : P.natDegree<2*k)
    (hPF : ∀ z∈Icc (0:ℝ) 7,
      innerBase z^k*weight z=partialFractionValue k P z) :
    (-1:ℝ)^k*outerMoment k=primitive k P 7-primitive k P 5 := by
  have h := outer_FTC k (primitive k P) (by
    intro z hz
    rw [hPF z hz]
    exact primitive_deriv k P hdeg z hz)
  rw [h]
  rw [←mul_assoc,←mul_pow]
  norm_num

end ActualPFIntegration
