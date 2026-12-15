import Mathlib
import LogEnclosure

namespace FiniteInhomogeneous

structure Row where
  q : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq

def dot (r : Row) (p x y : ℤ) : ℤ := r.q*p+r.a*x+r.b*y

def rowDet (r s t : Row) : ℤ :=
  r.q*(s.a*t.b-s.b*t.a)-r.a*(s.q*t.b-s.b*t.q)+r.b*(s.q*t.a-s.a*t.q)

theorem three_rows_force_zero (r s t : Row) (p x y : ℤ)
    (hd : rowDet r s t ≠ 0)
    (hr : dot r p x y = 0) (hs : dot s p x y = 0) (ht : dot t p x y = 0) :
    x=0 ∧ y=0 := by
  have hx : rowDet r s t*x=0 := by
    calc
      _ = (s.b*t.q-s.q*t.b)*dot r p x y+
          (t.b*r.q-t.q*r.b)*dot s p x y+
          (r.b*s.q-r.q*s.b)*dot t p x y := by simp only [rowDet,dot];ring
      _ = 0 := by rw [hr,hs,ht];ring
  have hy : rowDet r s t*y=0 := by
    calc
      _ = (s.q*t.a-s.a*t.q)*dot r p x y+
          (t.q*r.a-t.a*r.q)*dot s p x y+
          (r.q*s.a-r.a*s.q)*dot t p x y := by simp only [rowDet,dot];ring
      _ = 0 := by rw [hr,hs,ht];ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd,(mul_eq_zero.mp hy).resolve_left hd⟩

theorem row_integer_zero (r : Row) (p x y : ℤ)
    (l2 l3 E2 E3 U B : ℝ)
    (h2 : |(r.q:ℝ)*l2-r.a|≤E2)
    (h3 : |(r.q:ℝ)*l3-r.b|≤E3)
    (hx : |(x:ℝ)|≤U) (hy : |(y:ℝ)|≤U)
    (hf : |(p:ℝ)+(x:ℝ)*l2+(y:ℝ)*l3|≤B)
    (hc : |(r.q:ℝ)| * B+U*(E2+E3)<1) :
    dot r p x y = 0 := by
  have he2 : 0≤E2 := (abs_nonneg _).trans h2
  have he3 : 0≤E3 := (abs_nonneg _).trans h3
  have hid : (dot r p x y:ℝ) =
      (r.q:ℝ)*((p:ℝ)+(x:ℝ)*l2+(y:ℝ)*l3)-
      ((x:ℝ)*((r.q:ℝ)*l2-r.a)+(y:ℝ)*((r.q:ℝ)*l3-r.b)) := by
    simp only [dot,Int.cast_add,Int.cast_mul]
    ring
  have hbound : |(dot r p x y:ℝ)|<1 := by
    rw [hid]
    have htri :
        |(r.q:ℝ)*((p:ℝ)+(x:ℝ)*l2+(y:ℝ)*l3)-
          ((x:ℝ)*((r.q:ℝ)*l2-r.a)+(y:ℝ)*((r.q:ℝ)*l3-r.b))| ≤
        |(r.q:ℝ)*((p:ℝ)+(x:ℝ)*l2+(y:ℝ)*l3)|+
          |(x:ℝ)*((r.q:ℝ)*l2-r.a)+(y:ℝ)*((r.q:ℝ)*l3-r.b)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le ((r.q:ℝ)*((p:ℝ)+(x:ℝ)*l2+(y:ℝ)*l3))
          (-((x:ℝ)*((r.q:ℝ)*l2-r.a)+(y:ℝ)*((r.q:ℝ)*l3-r.b)))
    have hsum := abs_add_le ((x:ℝ)*((r.q:ℝ)*l2-r.a))
      ((y:ℝ)*((r.q:ℝ)*l3-r.b))
    rw [abs_mul] at htri
    rw [abs_mul,abs_mul] at hsum
    have hq := mul_le_mul_of_nonneg_left hf (abs_nonneg (r.q:ℝ))
    have hxh := mul_le_mul_of_nonneg_left h2 (abs_nonneg (x:ℝ))
    have hyh := mul_le_mul_of_nonneg_left h3 (abs_nonneg (y:ℝ))
    have hxu := mul_le_mul_of_nonneg_right hx he2
    have hyu := mul_le_mul_of_nonneg_right hy he3
    nlinarith
  by_contra hn
  have hz : (1:ℤ)≤|dot r p x y| := by
    have hp := abs_pos.mpr hn
    omega
  have hr : (1:ℝ)≤|(dot r p x y:ℝ)| := by exact_mod_cast hz
  linarith

theorem affine_error_of_bounds (x : ℝ) (lo hi S E : ℕ) (q a : ℤ)
    (hS : 0 < S) (hq : 0 ≤ q)
    (hlo : (lo:ℝ)/S ≤ x) (hhi : x ≤ (hi:ℝ)/S)
    (hleft : |q*(lo:ℤ)-a*(S:ℤ)| ≤ (E:ℤ))
    (hright : |q*(hi:ℤ)-a*(S:ℤ)| ≤ (E:ℤ)) :
    |(q:ℝ)*x-a| ≤ (E:ℝ)/S := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hqr : (0:ℝ) ≤ q := by exact_mod_cast hq
  have hl := (div_le_iff₀ hs).mp hlo
  have hu := (le_div_iff₀ hs).mp hhi
  have hql := mul_le_mul_of_nonneg_left hl hqr
  have hqu := mul_le_mul_of_nonneg_left hu hqr
  have hL : |(q:ℝ)*(lo:ℝ)-(a:ℝ)*(S:ℝ)| ≤ (E:ℝ) := by exact_mod_cast hleft
  have hU : |(q:ℝ)*(hi:ℝ)-(a:ℝ)*(S:ℝ)| ≤ (E:ℝ) := by exact_mod_cast hright
  apply (le_div_iff₀ hs).mpr
  rw [← abs_of_pos hs, ← abs_mul]
  apply abs_le.mpr
  rcases abs_le.mp hL with ⟨hLl,hLu⟩
  rcases abs_le.mp hU with ⟨hUl,hUu⟩
  constructor <;> nlinarith only [hql,hqu,hLl,hLu,hUl,hUu]


end FiniteInhomogeneous
