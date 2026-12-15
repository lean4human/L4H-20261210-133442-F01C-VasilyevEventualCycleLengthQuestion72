import ScaledCoefficients
import ActualTruncation

/-! Integer pole primitives from the canonical principal-coefficient formula.
The actual partial-fraction and interval-integral identities remain separate. -/
namespace RhinEnhancement.CoefficientClearing

theorem core_reflection : core.comp (Polynomial.C 70-Polynomial.X)=core := by
 norm_num [core,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
  Polynomial.add_comp,Polynomial.X_comp]
 ring

theorem numerator_reflection (k : ℕ) :
 (core^k).comp (Polynomial.C 70-Polynomial.X)=core^k := by
 rw [Polynomial.pow_comp,core_reflection]

noncomputable def endpointTerm (k l t D : ℕ) : ℚ :=
 (D:ℚ)*(70*(2:ℚ)^k)*poleCoefficient k l/(l-1:ℕ)/(t:ℚ)^(l-1)

theorem endpoint_term_integer (k l t D : ℕ)
 (hl1 : 2≤l) (hl : l≤2*k+1) (ht : 0<t)
 (htdiv : t∣840) (hDdiv : l-1∣D) :
 ∃ z : ℤ, endpointTerm k l t D=(z:ℚ) := by
 rcases htdiv with ⟨u,hu⟩
 rcases hDdiv with ⟨d,hd⟩
 have htp : (0:ℚ)<t := by exact_mod_cast ht
 have hlp : (0:ℚ)<(l-1:ℕ) := by exact_mod_cast (by omega : 0<l-1)
 have hden : (840:ℚ)^(l-1)≠0 := by positivity
 have hn := normalized_pole_coefficient k l (by omega) hl
 have ha : (70*(2:ℚ)^k)*poleCoefficient k l=(poleInteger k l:ℚ)*(840:ℚ)^(l-1) :=
  (div_eq_iff hden).mp hn
 have h840 : (840:ℚ)=(t:ℚ)*u := by exact_mod_cast hu
 have hD : (D:ℚ)=(l-1:ℕ)*d := by exact_mod_cast hd
 refine ⟨(d:ℤ)*poleInteger k l*(u:ℤ)^(l-1),?_⟩
 unfold endpointTerm
 rw [show (D:ℚ)*(70*(2:ℚ)^k)*poleCoefficient k l=
  (D:ℚ)*((70*(2:ℚ)^k)*poleCoefficient k l) by ring,ha,h840,hD]
 push_cast
 rw [mul_pow]
 field_simp [ne_of_gt htp,ne_of_gt hlp]

theorem endpoint_pair_integer (k l s t D : ℕ)
 (hl1 : 2≤l) (hl : l≤2*k+1) (hs : 0<s) (ht : 0<t)
 (hsdiv : s∣840) (htdiv : t∣840) (hDdiv : l-1∣D) :
 ∃ z : ℤ, endpointTerm k l s D-endpointTerm k l t D=(z:ℚ) := by
 rcases endpoint_term_integer k l s D hl1 hl hs hsdiv hDdiv with ⟨a,ha⟩
 rcases endpoint_term_integer k l t D hl1 hl ht htdiv hDdiv with ⟨b,hb⟩
 refine ⟨a-b,?_⟩
 rw [ha,hb]
 norm_cast

theorem endpoint_40_30_integer (k l D : ℕ)
 (hl1 : 2≤l) (hl : l≤2*k+1) (hDdiv : l-1∣D) :
 ∃ z : ℤ, endpointTerm k l 40 D-endpointTerm k l 30 D=(z:ℚ) :=
 endpoint_pair_integer k l 40 30 D hl1 hl (by omega) (by omega)
  (by norm_num) (by norm_num) hDdiv

theorem endpoint_42_28_integer (k l D : ℕ)
 (hl1 : 2≤l) (hl : l≤2*k+1) (hDdiv : l-1∣D) :
 ∃ z : ℤ, endpointTerm k l 42 D-endpointTerm k l 28 D=(z:ℚ) :=
 endpoint_pair_integer k l 42 28 D hl1 hl (by omega) (by omega)
  (by norm_num) (by norm_num) hDdiv

theorem common_log_integer (k D : ℕ) :
 ∃ z : ℤ, (70*(D:ℚ)*(2:ℚ)^k)*poleCoefficient k 1=(z:ℚ) := by
 rcases pole_coefficient_one_integer k with ⟨a,ha⟩
 refine ⟨(D:ℤ)*a,?_⟩
 calc
  _=(D:ℚ)*((70*(2:ℚ)^k)*poleCoefficient k 1) := by ring
  _=(D:ℚ)*(a:ℚ) := by rw [ha]
  _=_ := by push_cast;rfl

end RhinEnhancement.CoefficientClearing
