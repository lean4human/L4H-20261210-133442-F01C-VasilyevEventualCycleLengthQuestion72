import WideModel

namespace FiniteInhomogeneous

structure RationalBand where
  upper : ℕ
  denominator : ℕ
  r : Row
  s : Row
  t : Row
  deriving DecidableEq

def rationalRowValid (c : LogSpec) (D U : ℕ) (r : Row) : Bool :=
  decide (0 ≤ r.q ∧ r.q.natAbs*c.scale+U*(error2 c r+error3 c r)*D < c.scale*D)

def rationalBandValid (c : LogSpec) (b : RationalBand) : Bool :=
  decide (0 < b.denominator ∧ rowDet b.r b.s b.t ≠ 0 ∧
    rationalRowValid c b.denominator b.upper b.r=true ∧
    rationalRowValid c b.denominator b.upper b.s=true ∧
    rationalRowValid c b.denominator b.upper b.t=true)

theorem rational_row_cost (c : LogSpec) (D U : ℕ) (r : Row)
    (hs : 0 < c.scale) (hD : 0 < D) (h : rationalRowValid c D U r=true) :
    |(r.q:ℝ)| * (1/(D:ℝ))+
      (U:ℝ)*((error2 c r:ℝ)/c.scale+(error3 c r:ℝ)/c.scale) < 1 := by
  have hp : 0 ≤ r.q ∧ r.q.natAbs*c.scale+U*(error2 c r+error3 c r)*D < c.scale*D := by
    simpa only [rationalRowValid,decide_eq_true_eq] using h
  have hsR : (0:ℝ) < c.scale := by exact_mod_cast hs
  have hDR : (0:ℝ) < D := by exact_mod_cast hD
  have hn : (r.q.natAbs:ℝ)*c.scale+(U:ℝ)*(error2 c r+error3 c r)*D <
      (c.scale:ℝ)*D := by exact_mod_cast hp.2
  have hq : |(r.q:ℝ)|=(r.q.natAbs:ℝ) := by simp
  rw [hq]
  calc
    _=((r.q.natAbs:ℝ)*c.scale+(U:ℝ)*(error2 c r+error3 c r)*D)/
        ((c.scale:ℝ)*D) := by field_simp [ne_of_gt hsR,ne_of_gt hDR]
    _ < 1 := (div_lt_one (mul_pos hsR hDR)).mpr hn

theorem rational_lower (c : LogSpec) (b : RationalBand)
    (hs : 0 < c.scale) (hlog : LogEnclosures c) (hb : rationalBandValid c b=true)
    (p x y : ℤ) (hpos : 0 < max x.natAbs y.natAbs)
    (hupper : max x.natAbs y.natAbs ≤ b.upper) :
    1/(b.denominator:ℝ) ≤ |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  have hv : 0 < b.denominator ∧ rowDet b.r b.s b.t ≠ 0 ∧
      rationalRowValid c b.denominator b.upper b.r=true ∧
      rationalRowValid c b.denominator b.upper b.s=true ∧
      rationalRowValid c b.denominator b.upper b.t=true := by
    simpa only [rationalBandValid,decide_eq_true_eq] using hb
  have hxr : |(x:ℝ)| ≤ (b.upper:ℝ) := by
    have hn : x.natAbs ≤ b.upper := (le_max_left _ _).trans hupper
    have hc : (x.natAbs:ℝ) ≤ (b.upper:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
  have hyr : |(y:ℝ)| ≤ (b.upper:ℝ) := by
    have hn : y.natAbs ≤ b.upper := (le_max_right _ _).trans hupper
    have hc : (y.natAbs:ℝ) ≤ (b.upper:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
  by_contra hf
  have hsmall := lt_of_not_ge hf
  have hz (r : Row) (hr : rationalRowValid c b.denominator b.upper r=true) : dot r p x y=0 := by
    have hq : 0 ≤ r.q := by
      have hp : 0 ≤ r.q ∧ r.q.natAbs*c.scale+b.upper*(error2 c r+error3 c r)*b.denominator < c.scale*b.denominator := by
        simpa only [rationalRowValid,decide_eq_true_eq] using hr
      exact hp.1
    exact row_integer_zero r p x y (Real.log 2) (Real.log 3)
      ((error2 c r:ℝ)/c.scale) ((error3 c r:ℝ)/c.scale) b.upper
      (1/(b.denominator:ℝ)) (error2_approx c r hs hq hlog) (error3_approx c r hs hq hlog)
      hxr hyr hsmall.le (rational_row_cost c b.denominator b.upper r hs hv.1 hr)
  have hxy := three_rows_force_zero b.r b.s b.t p x y hv.2.1
    (hz b.r hv.2.2.1) (hz b.s hv.2.2.2.1) (hz b.t hv.2.2.2.2)
  simp only [hxy.1,hxy.2,Int.natAbs_zero,max_self] at hpos
  omega


end FiniteInhomogeneous
