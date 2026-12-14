import ActualTruncation
import EndpointClearing

noncomputable section

namespace ActualPartialFractions
open Polynomial
open scoped BigOperators

def B : ℂ[X] := C 70-X
def N (k : ℕ) : ℂ[X] := EffectiveCauchy.integerNumerator k
def A (k : ℕ) : ℂ[X] := EffectiveCauchy.TaylorDivisibility.canonicalTruncation k
def m (k : ℕ) : ℕ := 2*k+1
def denom (k : ℕ) : ℂ[X] := X^(m k)*B^(m k)

def principal (T : ℂ[X]) (d : ℕ) : ℂ[X] :=
  T*B^d+(T.comp B)*X^d

theorem B_comp_B : B.comp B=(X:ℂ[X]) := by
  norm_num [B,sub_comp]

theorem reflect_involution (P : ℂ[X]) : (P.comp B).comp B=P := by
  rw [comp_assoc,B_comp_B,comp_X]

theorem principal_reflection (T : ℂ[X]) (d : ℕ) :
    (principal T d).comp B=principal T d := by
  simp only [principal,add_comp,mul_comp,pow_comp,B_comp_B,X_comp,reflect_involution]
  ring

theorem X_B_coprime : IsCoprime (X:ℂ[X]) B := by
  refine ⟨C (1/70:ℂ),C (1/70:ℂ),?_⟩
  calc
    _=C (1/70:ℂ)*C 70 := by dsimp [B];ring
    _=1 := by norm_num [←C_mul]

theorem paired_principal_dvd (P T : ℂ[X]) (d : ℕ)
    (href : P.comp B=P) (hX : (X:ℂ[X])^d ∣ P-T*B^d) :
    (X:ℂ[X])^d*B^d ∣ P-principal T d := by
  have hXT : (X:ℂ[X])^d ∣ P-principal T d := by
    have hsecond : (X:ℂ[X])^d ∣ (T.comp B)*X^d := ⟨T.comp B,by ring⟩
    simpa only [principal,sub_add_eq_sub_sub] using dvd_sub hX hsecond
  have hrefT : (P-principal T d).comp B=P-principal T d := by
    rw [sub_comp,href,principal_reflection]
  have hBT : B^d ∣ P-principal T d := by
    obtain ⟨Q,hQ⟩ := hXT
    refine ⟨Q.comp B,?_⟩
    calc
      P-principal T d=(P-principal T d).comp B := hrefT.symm
      _=((X:ℂ[X])^d*Q).comp B := by rw [hQ]
      _=B^d*(Q.comp B) := by simp only [mul_comp,pow_comp,X_comp]
  exact (X_B_coprime.pow (m:=d) (n:=d)).mul_dvd hXT hBT

theorem actual_numerator_reflection (k : ℕ) : (N k).comp B=N k := by
  change ((RhinEnhancement.CoefficientClearing.core^k).map (Int.castRingHom ℂ)).comp B=
    (RhinEnhancement.CoefficientClearing.core^k).map (Int.castRingHom ℂ)
  have h := congrArg (fun P : ℤ[X] => P.map (Int.castRingHom ℂ))
    (RhinEnhancement.CoefficientClearing.numerator_reflection k)
  simpa [B,Polynomial.map_comp,Polynomial.C_ofNat] using h

theorem actual_denom_dvd (k : ℕ) : denom k ∣ N k-principal (A k) (m k) := by
  exact paired_principal_dvd (N k) (A k) (m k) (actual_numerator_reflection k)
    (EffectiveCauchy.TaylorDivisibility.actual_X_pow_dvd_canonical_remainder k)

theorem B_natDegree : B.natDegree=1 := by
  have h : B= -((X:ℂ[X])-C 70) := by dsimp [B];ring
  rw [h,natDegree_neg,natDegree_X_sub_C]

theorem principal_natDegree_le (T : ℂ[X]) (d n : ℕ) (hT : T.natDegree≤n) :
    (principal T d).natDegree≤n+d := by
  have hpowB : (B^d).natDegree≤d := by simp [natDegree_pow,B_natDegree]
  have hpowX : ((X:ℂ[X])^d).natDegree≤d := by simp
  have href : (T.comp B).natDegree≤n := by
    have h := natDegree_comp_le (p:=T) (q:=B)
    have h' : (T.comp B).natDegree≤T.natDegree := by
      simpa only [B_natDegree,Nat.mul_one] using h
    exact h'.trans hT
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le_of_le hT hpowB) (natDegree_mul_le_of_le href hpowX))

def integerDenom (k : ℕ) : ℤ[X] := X^(m k)*(X-C 70)^(m k)
def integerPart (k : ℕ) : ℤ[X] :=
  -((RhinEnhancement.CoefficientClearing.core^k) /ₘ integerDenom k)
def integerRemainder (k : ℕ) : ℤ[X] :=
  (RhinEnhancement.CoefficientClearing.core^k) %ₘ integerDenom k

theorem integerDenom_monic (k : ℕ) : (integerDenom k).Monic := by
  exact (monic_X.pow _).mul ((monic_X_sub_C _).pow _)

theorem integerDenom_natDegree (k : ℕ) : (integerDenom k).natDegree=2*(m k) := by
  rw [integerDenom,natDegree_mul ((monic_X.pow _).ne_zero) (((monic_X_sub_C _).pow _).ne_zero)]
  rw [natDegree_X_pow,natDegree_pow,natDegree_X_sub_C]
  omega

theorem mapped_integerDenom (k : ℕ) :
    (integerDenom k).map (Int.castRingHom ℂ)= -denom k := by
  have hB : (X:ℂ[X])-C 70= -B := by dsimp [B];ring
  simp only [integerDenom,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sub,Polynomial.map_C,denom]
  norm_num only [map_ofNat] 
  change X^(m k)*((X:ℂ[X])-C 70)^(m k)= -(X^(m k)*B^(m k))
  rw [hB,neg_pow]
  simp [m,pow_add,pow_mul]

theorem integer_remainder_decomposition (k : ℕ) :
    N k=(integerPart k).map (Int.castRingHom ℂ)*denom k+
      (integerRemainder k).map (Int.castRingHom ℂ) := by
  have h := congrArg (fun P : ℤ[X] => P.map (Int.castRingHom ℂ))
    (modByMonic_add_div (RhinEnhancement.CoefficientClearing.core^k) (integerDenom k))
  simp only [Polynomial.map_add,Polynomial.map_mul,mapped_integerDenom] at h
  change N k= _
  dsimp [N,EffectiveCauchy.integerNumerator]
  rw [←h]
  simp only [integerPart,Polynomial.map_neg,integerRemainder]
  ring

theorem denom_natDegree (k : ℕ) : (denom k).natDegree=2*(m k) := by
  rw [denom,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (by
    intro h;have hd:=congrArg natDegree h;rw [B_natDegree,natDegree_zero] at hd;omega))]
  simp [natDegree_pow,B_natDegree]
  omega

theorem actual_principal_degree_lt (k : ℕ) :
    (principal (A k) (m k)).natDegree < (denom k).natDegree := by
  have h := principal_natDegree_le (A k) (m k) (2*k)
    (EffectiveCauchy.TaylorDivisibility.canonicalTruncation_natDegree k)
  rw [denom_natDegree]
  dsimp [m] at *
  omega

theorem mapped_integerRemainder_degree_lt (k : ℕ) :
    ((integerRemainder k).map (Int.castRingHom ℂ)).natDegree < (denom k).natDegree := by
  have hn : integerDenom k≠1 := by
    intro h
    have hd:=congrArg natDegree h
    rw [integerDenom_natDegree,natDegree_one] at hd
    dsimp [m] at hd
    omega
  have h := natDegree_modByMonic_lt (RhinEnhancement.CoefficientClearing.core^k)
    (integerDenom_monic k) hn
  rw [integerDenom_natDegree] at h
  rw [denom_natDegree]
  exact natDegree_map_le.trans_lt h

theorem actual_remainder_eq_principal (k : ℕ) :
    (integerRemainder k).map (Int.castRingHom ℂ)=principal (A k) (m k) := by
  have hd1 := actual_denom_dvd k
  have hd2 : denom k ∣ N k-(integerRemainder k).map (Int.castRingHom ℂ) := by
    rw [integer_remainder_decomposition]
    refine ⟨(integerPart k).map (Int.castRingHom ℂ),?_⟩
    ring
  have hd : denom k ∣ (integerRemainder k).map (Int.castRingHom ℂ)-principal (A k) (m k) := by
    have h:=dvd_sub hd1 hd2
    convert h using 1; ring
  by_contra hn
  have hz : (integerRemainder k).map (Int.castRingHom ℂ)-principal (A k) (m k)≠0 :=
    sub_ne_zero.mpr hn
  have hlo:=natDegree_le_of_dvd hd hz
  have hhi: ((integerRemainder k).map (Int.castRingHom ℂ)-principal (A k) (m k)).natDegree <
      (denom k).natDegree := by
    exact (natDegree_sub_le _ _).trans_lt (max_lt
      (mapped_integerRemainder_degree_lt k) (actual_principal_degree_lt k))
  omega

theorem actual_polynomial_identity (k : ℕ) :
    N k=(integerPart k).map (Int.castRingHom ℂ)*denom k+
      A k*B^(m k)+(A k).comp B*X^(m k) := by
  rw [integer_remainder_decomposition,actual_remainder_eq_principal]
  dsimp [principal]
  ring

theorem arithmeticCore_natDegree_le :
    RhinEnhancement.CoefficientClearing.core.natDegree≤6 := by
  unfold RhinEnhancement.CoefficientClearing.core
  compute_degree!

theorem integerPart_natDegree_lt (k : ℕ) (hk : 1≤k) :
    (integerPart k).natDegree < 2*k := by
  rw [integerPart,natDegree_neg,natDegree_divByMonic _ (integerDenom_monic k),
    natDegree_pow,integerDenom_natDegree]
  have h := arithmeticCore_natDegree_le
  have hmul := Nat.mul_le_mul_left k h
  dsimp [m]
  omega




end ActualPartialFractions
