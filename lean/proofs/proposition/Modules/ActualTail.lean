import ActualForms
import Core296Errors
import Tail4480

noncomputable section
namespace Global4480
open ActualCore296
open scoped BigOperators

private theorem weighted_strict (x y u v a : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hxy : 0<x+y) (hu : a<u) (hv : a<v) : a*(x+y)<x*u+y*v := by
  have hxn := mul_nonneg hx (le_of_lt (sub_pos.mpr hu))
  have hyn := mul_nonneg hy (le_of_lt (sub_pos.mpr hv))
  by_cases hxp : 0<x
  · have hp := mul_pos hxp (sub_pos.mpr hu)
    nlinarith
  · have hyp : 0<y := by linarith
    have hp := mul_pos hyp (sub_pos.mpr hv)
    nlinarith

private theorem weighted_step (x y u v up vp : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hxy : 0<x+y) (hu : u/2000<up) (hv : v/2000<vp) :
    (x*u+y*v)/2000<x*up+y*vp := by
  have hxn := mul_nonneg hx (le_of_lt (sub_pos.mpr hu))
  have hyn := mul_nonneg hy (le_of_lt (sub_pos.mpr hv))
  by_cases hxp : 0<x
  · have hp := mul_pos hxp (sub_pos.mpr hu)
    nlinarith
  · have hyp : 0<y := by linarith
    have hp := mul_pos hyp (sub_pos.mpr hv)
    nlinarith

/-- Unconditional actual integral family, after a phase has been selected.
The only phase premise will be discharged by the elementary basis/sign adapter. -/
theorem actual_tail_of_phase (p x y : ℤ) (H Q : ℝ) (base : ℕ)
    (hH : (10:ℝ)^800≤H) (hQ : 2000<Q) (hcomp : Q≤5*H)
    (hQeq : Q=max |(x:ℝ)| |(y:ℝ)|) (hbase : base=1 ∨ base=2)
    (hphase : ∀ j : ℕ,
      |(x:ℝ)*innerError (base+2*j)+(y:ℝ)*outerError (base+2*j)| = 
        |(x:ℝ)| * |innerError (base+2*j)| + |(y:ℝ)| * |outerError (base+2*j)|) :
    H^(-ExplicitTail4480.alpha)<
      |(p:ℝ)+(x:ℝ)*Real.log ((4:ℝ)/3)+(y:ℝ)*Real.log ((9:ℝ)/8)| := by
  have hbp : 1≤base := by rcases hbase with rfl|rfl <;> omega
  have hxy : 0< |(x:ℝ)| + |(y:ℝ)| := by
    have hx:=abs_nonneg (x:ℝ)
    have hy:=abs_nonneg (y:ℝ)
    have hle : Q≤ |(x:ℝ)| + |(y:ℝ)| := by
      rw [hQeq]
      exact max_le (by linarith) (by linarith)
    linarith
  have hf : ∀ j : ℕ, ∃ r p₁ p₂ : ℤ,
      innerError (base+2*j)=(r:ℝ)*Real.log ((4:ℝ)/3)-(p₁:ℝ) ∧
      outerError (base+2*j)=(r:ℝ)*Real.log ((9:ℝ)/8)-(p₂:ℝ) ∧
      |(r:ℝ)| ≤(14/9:ℝ)*(377:ℝ)^(2*(base+2*j)) := by
    intro j
    obtain ⟨r,p₁,p₂,_,h₁,h₂,hg⟩ :=
      ActualIntegerForms.actual_regularized_forms_with_growth (base+2*j) (by omega)
    exact ⟨r,p₁,p₂,h₁,h₂,hg⟩
  choose r p₁ p₂ hi ho hg using hf
  let S : ℕ→ℝ := fun j =>
    |(x:ℝ)| * |innerError (base+2*j)| + |(y:ℝ)| * |outerError (base+2*j)|
  let e : ℕ→ℝ := fun j =>
    (x:ℝ)*innerError (base+2*j)+(y:ℝ)*outerError (base+2*j)
  let M : ℕ→ℤ := fun j => r j*p+x*p₁ j+y*p₂ j
  apply ExplicitTail4480.tail4480_of_families H Q
    ((p:ℝ)+(x:ℝ)*Real.log ((4:ℝ)/3)+(y:ℝ)*Real.log ((9:ℝ)/8))
    (2*base) S e r M hH (by linarith) hcomp
  · have hi0 := inner_parity_seed base hbase
    have ho0 := outer_parity_seed base hbase
    have hs := weighted_strict |(x:ℝ)| |(y:ℝ)| |innerError base| |outerError base|
      (1/4000) (abs_nonneg _) (abs_nonneg _) hxy hi0 ho0
    have hsum : Q≤ |(x:ℝ)| + |(y:ℝ)| := by
      rw [hQeq]
      exact max_le (by linarith [abs_nonneg (y:ℝ)]) (by linarith [abs_nonneg (x:ℝ)])
    dsimp [S]
    nlinarith
  · intro j
    have hi' := inner_step_lower (base+2*j)
    have ho' := outer_step_lower (base+2*j)
    have he : base+2*(j+1)=base+2*j+2 := by omega
    dsimp [S]
    rw [he]
    apply weighted_step _ _ _ _ _ _ (abs_nonneg _) (abs_nonneg _) hxy
    · linarith
    · linarith
  · intro j
    have hn : 2*(base+2*j)=2*base+4*j := by omega
    have hi' := le_of_lt (inner_upper (base+2*j))
    have ho' := le_of_lt (outer_upper (base+2*j))
    have hx : |(x:ℝ)| ≤Q := by rw [hQeq];exact le_max_left _ _
    have hy : |(y:ℝ)| ≤Q := by rw [hQeq];exact le_max_right _ _
    dsimp [S]
    change _≤2*Q*(33/125:ℝ)^(2*base+4*j)
    rw [hn] at hi' ho'
    have hR : 0≤(33/125:ℝ)^(2*base+4*j) := by positivity
    have hxi := mul_le_mul_of_nonneg_left hi' (abs_nonneg (x:ℝ))
    have hyo := mul_le_mul_of_nonneg_left ho' (abs_nonneg (y:ℝ))
    have hxR := mul_le_mul_of_nonneg_right hx hR
    have hyR := mul_le_mul_of_nonneg_right hy hR
    linarith
  · exact hphase
  · intro j
    dsimp [M,e]
    rw [hi j,ho j]
    push_cast
    ring
  · intro j
    have hn : 2*(base+2*j)=2*base+4*j := by omega
    simpa only [hn] using hg j

end Global4480
