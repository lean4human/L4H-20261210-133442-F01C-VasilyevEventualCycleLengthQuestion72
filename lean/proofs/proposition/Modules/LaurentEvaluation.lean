import ActualTruncation
import CoreMoments

namespace EffectiveCauchy.LaurentEvaluation
open scoped Polynomial BigOperators
open Polynomial TaylorDivisibility

noncomputable abbrev A (k l : ℕ) : ℂ :=
  (RhinEnhancement.CoefficientClearing.poleCoefficient k l:ℂ)

theorem canonical_div_eq_laurent_sum (k : ℕ) (x : ℂ) (hx : x≠0) :
    (canonicalTruncation k).eval x/x^(2*k+1)=
      ∑ j∈Finset.range (2*k+1), A k (j+1)/x^(j+1) := by
  calc
    _=∑ j∈Finset.range (2*k+1), A k (2*k+1-j)*x^j/x^(2*k+1) := by
      simp only [canonicalTruncation,eval_finset_sum,eval_monomial,Finset.sum_div,A]
    _=∑ j∈Finset.range (2*k+1),
        A k (2*k+1-(2*k+1-1-j))*x^(2*k+1-1-j)/x^(2*k+1) :=
      (Finset.sum_range_reflect
        (fun j => A k (2*k+1-j)*x^j/x^(2*k+1)) (2*k+1)).symm
    _=_ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j≤2*k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
      have hi : 2*k+1-(2*k+1-1-j)=j+1 := by omega
      have he : (2*k+1-1-j)+(j+1)=2*k+1 := by omega
      rw [hi]
      apply (div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx)).mpr
      rw [mul_assoc,←pow_add,he]

theorem canonical_div_eq_first_add_tail (k : ℕ) (x : ℂ) (hx : x≠0) :
    (canonicalTruncation k).eval x/x^(2*k+1)=
      A k 1/x+∑ j∈Finset.range (2*k), A k (j+2)/x^(j+2) := by
  rw [canonical_div_eq_laurent_sum k x hx,Finset.sum_range_succ']
  simp only [Nat.zero_add,pow_one,Nat.add_assoc]
  ring

theorem canonical_pair_eq_first_add_tail (k : ℕ) (x : ℂ)
    (hx : x≠0) (hy : (70:ℂ)-x≠0) :
    (canonicalTruncation k).eval x/x^(2*k+1)+
      (canonicalTruncation k).eval (70-x)/(70-x)^(2*k+1)=
      A k 1*(x⁻¹+(70-x)⁻¹)+
        ∑ j∈Finset.range (2*k),
          A k (j+2)*((x^(j+2))⁻¹+((70-x)^(j+2))⁻¹) := by
  rw [canonical_div_eq_first_add_tail k x hx,canonical_div_eq_first_add_tail k (70-x) hy]
  simp_rw [div_eq_mul_inv,mul_add]
  rw [Finset.sum_add_distrib]
  ring

end EffectiveCauchy.LaurentEvaluation

