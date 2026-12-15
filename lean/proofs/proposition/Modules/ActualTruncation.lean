import TaylorDivisibility
import CoefficientBridge

namespace EffectiveCauchy.TaylorDivisibility
open scoped Polynomial BigOperators
open Polynomial

noncomputable def canonicalTruncation (k : ℕ) : ℂ[X] :=
  ∑ j∈Finset.range (2*k+1), monomial j
    (RhinEnhancement.CoefficientClearing.poleCoefficient k (2*k+1-j):ℂ)

theorem actual_truncation_eq_canonical (k : ℕ) :
    truncation (integerNumerator k) (2*k) (2*k)=canonicalTruncation k := by
  unfold truncation canonicalTruncation
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (monomial j)
  have hf : quotient (integerNumerator k) (2*k)=core k :=
    (actual_core_eq_polynomial_quotient k).symm
  rw [hf]
  have hjle : j≤2*k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  have he : 2*k+1-(2*k+1-j)=j := by omega
  simpa only [poleTaylorCoefficient,he] using
    actual_pole_taylor_eq_poleCoefficient k (2*k+1-j)

theorem canonicalTruncation_natDegree (k : ℕ) :
    (canonicalTruncation k).natDegree≤2*k := by
  rw [←actual_truncation_eq_canonical]
  exact truncation_natDegree _ _ _

theorem actual_X_pow_dvd_canonical_remainder (k : ℕ) :
    (X:ℂ[X])^(2*k+1) ∣
      integerNumerator k-canonicalTruncation k*(C 70-X)^(2*k+1) := by
  simpa only [actual_truncation_eq_canonical] using
    X_pow_dvd_taylor_remainder (integerNumerator k) (2*k) (2*k)

theorem actual_X_pow_dvd_derivative_remainder (k : ℕ) :
    (X:ℂ[X])^(2*k+1) ∣
      integerNumerator k-truncation (integerNumerator k) (2*k) (2*k)*(C 70-X)^(2*k+1) :=
  X_pow_dvd_taylor_remainder (integerNumerator k) (2*k) (2*k)

end EffectiveCauchy.TaylorDivisibility

