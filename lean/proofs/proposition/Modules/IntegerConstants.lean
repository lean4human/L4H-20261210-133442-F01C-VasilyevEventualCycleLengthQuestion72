import Primitives

open scoped BigOperators Polynomial
open RhinEnhancement.CoefficientClearing
namespace ActualPFIntegration

theorem integer_sum {ι : Type*} (s : Finset ι) (f : ι→ℚ)
    (h : ∀ i∈s, ∃ z : ℤ, f i=(z:ℚ)) :
    ∃ z : ℤ, (∑ i∈s, f i)=(z:ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x,hx⟩ := h a (by simp)
    obtain ⟨y,hy⟩ := ih (fun i hi => h i (by simp [hi]))
    refine ⟨x+y,?_⟩
    simp only [Finset.sum_insert ha,hx,hy,Int.cast_add]

noncomputable def rationalPolynomialPrimitive (P : ℤ[X]) (n t : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (P.coeff j:ℚ)/(j+1)*(t:ℚ)^(j+1)

theorem polynomial_primitive_integer (P : ℤ[X]) (n D t : ℕ)
    (hD : ∀ j<n, j+1∣D) :
    ∃ z : ℤ, (D:ℚ)*rationalPolynomialPrimitive P n t=(z:ℚ) := by
  unfold rationalPolynomialPrimitive
  rw [Finset.mul_sum]
  apply integer_sum
  intro j hj
  obtain ⟨d,hd⟩ := hD j (Finset.mem_range.mp hj)
  refine ⟨(P.coeff j)*(d:ℤ)*(t:ℤ)^(j+1),?_⟩
  have hd' : (D:ℚ)=(j+1:ℕ)*(d:ℚ) := by exact_mod_cast hd
  rw [hd']
  push_cast
  field_simp

noncomputable def rationalPolePrimitive (j s t : ℕ) : ℚ :=
  -(1/(j+1):ℚ)*(((s:ℚ)^(j+1))⁻¹-((t:ℚ)^(j+1))⁻¹)

noncomputable def constantPart (k : ℕ) (P : ℤ[X]) (t : ℕ) : ℚ :=
  rationalPolynomialPrimitive P (2*k) (35+t)+
  ∑ j ∈ Finset.range (2*k),
    poleCoefficient k (j+2)*rationalPolePrimitive j (35+t) (35-t)

theorem normalized_pole_primitive_integer (k D j s t : ℕ)
    (hj : j<2*k) (hs : 0<s) (ht : 0<t)
    (hsd : s∣840) (htd : t∣840) (hD : j+1∣D) :
    ∃ z : ℤ, (70*(D:ℚ)*2^k)*
      (poleCoefficient k (j+2)*rationalPolePrimitive j s t)=(z:ℚ) := by
  obtain ⟨z,hz⟩ := endpoint_pair_integer k (j+2) t s D
    (by omega) (by omega) ht hs htd hsd (by simpa using hD)
  refine ⟨z,?_⟩
  rw [←hz]
  unfold endpointTerm rationalPolePrimitive
  rw [show j+2-1=j+1 by omega]
  push_cast
  ring

theorem constant_part_integer (k D : ℕ) (P : ℤ[X]) (t : ℕ)
    (ht : t<35) (hsd : 35+t∣840) (htd : 35-t∣840)
    (hD : ∀ j<2*k, j+1∣D) :
    ∃ z : ℤ, (70*(D:ℚ)*2^k)*constantPart k P t=(z:ℚ) := by
  obtain ⟨a,ha⟩ := polynomial_primitive_integer P (2*k) D (35+t) hD
  obtain ⟨b,hb⟩ : ∃ z : ℤ, (70*(D:ℚ)*2^k)*
      (∑ j∈Finset.range (2*k),
        poleCoefficient k (j+2)*rationalPolePrimitive j (35+t) (35-t))=(z:ℚ) := by
    rw [Finset.mul_sum]
    apply integer_sum
    intro j hj
    exact normalized_pole_primitive_integer k D j (35+t) (35-t)
      (Finset.mem_range.mp hj) (by omega) (by omega) hsd htd (hD j (Finset.mem_range.mp hj))
  refine ⟨(70*(2:ℤ)^k)*a+b,?_⟩
  unfold constantPart
  rw [mul_add,hb,show (70*(D:ℚ)*2^k)*rationalPolynomialPrimitive P (2*k) (35+t)=
    (70*2^k)*((D:ℚ)*rationalPolynomialPrimitive P (2*k) (35+t)) by ring,ha]
  push_cast
  ring

theorem primitive_split (k : ℕ) (P : ℤ[X]) (t : ℕ) (ht : t≤35) :
    primitive k P (t:ℝ)=
      (poleCoefficient k 1:ℝ)*ActualCoreSeeds.logRatio (t:ℝ)+(constantPart k P t:ℝ) := by
  unfold primitive constantPart polynomialPrimitive rationalPolynomialPrimitive
  unfold polePrimitive rationalPolePrimitive ActualCoreSeeds.poleDiff
  push_cast [Nat.cast_sub ht]
  ring

end ActualPFIntegration
