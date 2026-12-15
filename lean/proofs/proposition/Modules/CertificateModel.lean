import LinearFormsBridge

namespace FiniteInhomogeneous

structure LogSpec where
  scale : ℕ
  lo2 : ℕ
  hi2 : ℕ
  lo3 : ℕ
  hi3 : ℕ
  deriving DecidableEq

def error2 (c : LogSpec) (r : Row) : ℕ :=
  max (r.q*(c.lo2:ℤ)-r.a*(c.scale:ℤ)).natAbs
      (r.q*(c.hi2:ℤ)-r.a*(c.scale:ℤ)).natAbs

def error3 (c : LogSpec) (r : Row) : ℕ :=
  max (r.q*(c.lo3:ℤ)-r.b*(c.scale:ℤ)).natAbs
      (r.q*(c.hi3:ℤ)-r.b*(c.scale:ℤ)).natAbs

def rowValid (c : LogSpec) (d L U : ℕ) (r : Row) : Bool :=
  decide (0≤r.q ∧ r.q.natAbs*c.scale+U*(error2 c r+error3 c r)*L^d < c.scale*L^d)

structure Band where
  lower : ℕ
  upper : ℕ
  r : Row
  s : Row
  t : Row
  deriving DecidableEq

def bandValid (c : LogSpec) (d : ℕ) (b : Band) : Bool :=
  decide (0<b.lower ∧ b.upper=2*b.lower ∧ rowDet b.r b.s b.t≠0 ∧
    rowValid c d b.lower b.upper b.r=true ∧
    rowValid c d b.lower b.upper b.s=true ∧
    rowValid c d b.lower b.upper b.t=true)

def LogEnclosures (c : LogSpec) : Prop :=
  (c.lo2:ℝ)/c.scale≤Real.log 2 ∧ Real.log 2≤(c.hi2:ℝ)/c.scale ∧
  (c.lo3:ℝ)/c.scale≤Real.log 3 ∧ Real.log 3≤(c.hi3:ℝ)/c.scale

theorem error2_approx (c : LogSpec) (r : Row) (hs : 0<c.scale)
    (hq : 0≤r.q) (hlog : LogEnclosures c) :
    |(r.q:ℝ)*Real.log 2-r.a|≤(error2 c r:ℝ)/c.scale := by
  have hl : |r.q*(c.lo2:ℤ)-r.a*(c.scale:ℤ)|≤(error2 c r:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_left
      (r.q*(c.lo2:ℤ)-r.a*(c.scale:ℤ)).natAbs
      (r.q*(c.hi2:ℤ)-r.a*(c.scale:ℤ)).natAbs)
  have hu : |r.q*(c.hi2:ℤ)-r.a*(c.scale:ℤ)|≤(error2 c r:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_right
      (r.q*(c.lo2:ℤ)-r.a*(c.scale:ℤ)).natAbs
      (r.q*(c.hi2:ℤ)-r.a*(c.scale:ℤ)).natAbs)
  exact affine_error_of_bounds (Real.log 2) c.lo2 c.hi2 c.scale (error2 c r)
    r.q r.a hs hq hlog.1 hlog.2.1 hl hu

theorem error3_approx (c : LogSpec) (r : Row) (hs : 0<c.scale)
    (hq : 0≤r.q) (hlog : LogEnclosures c) :
    |(r.q:ℝ)*Real.log 3-r.b|≤(error3 c r:ℝ)/c.scale := by
  have hl : |r.q*(c.lo3:ℤ)-r.b*(c.scale:ℤ)|≤(error3 c r:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_left
      (r.q*(c.lo3:ℤ)-r.b*(c.scale:ℤ)).natAbs
      (r.q*(c.hi3:ℤ)-r.b*(c.scale:ℤ)).natAbs)
  have hu : |r.q*(c.hi3:ℤ)-r.b*(c.scale:ℤ)|≤(error3 c r:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_max_right
      (r.q*(c.lo3:ℤ)-r.b*(c.scale:ℤ)).natAbs
      (r.q*(c.hi3:ℤ)-r.b*(c.scale:ℤ)).natAbs)
  exact affine_error_of_bounds (Real.log 3) c.lo3 c.hi3 c.scale (error3 c r)
    r.q r.b hs hq hlog.2.2.1 hlog.2.2.2 hl hu

theorem checked_row_cost (c : LogSpec) (d L U : ℕ) (r : Row)
    (hs : 0<c.scale) (hL : 0<L) (h : rowValid c d L U r=true) :
    |(r.q:ℝ)| * (1/(L:ℝ)^d)+
      (U:ℝ)*((error2 c r:ℝ)/c.scale+(error3 c r:ℝ)/c.scale)<1 := by
  have hnat : r.q.natAbs*c.scale+U*(error2 c r+error3 c r)*L^d < c.scale*L^d := by
    have hp : 0≤r.q ∧ r.q.natAbs*c.scale+U*(error2 c r+error3 c r)*L^d < c.scale*L^d := by
      simpa only [rowValid,decide_eq_true_eq] using h
    exact hp.2
  have hsR : (0:ℝ)<c.scale := by exact_mod_cast hs
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hp : (0:ℝ)<(L:ℝ)^d := pow_pos hLR _
  have hn : (r.q.natAbs:ℝ)*c.scale+(U:ℝ)*(error2 c r+error3 c r)*(L:ℝ)^d <
      (c.scale:ℝ)*(L:ℝ)^d := by exact_mod_cast hnat
  have hq : |(r.q:ℝ)|=(r.q.natAbs:ℝ) := by simp
  rw [hq]
  calc
    _=((r.q.natAbs:ℝ)*c.scale+(U:ℝ)*(error2 c r+error3 c r)*(L:ℝ)^d)/
        ((c.scale:ℝ)*(L:ℝ)^d) := by
      field_simp [ne_of_gt hsR,ne_of_gt hp]
    _<1 := (div_lt_one (mul_pos hsR hp)).mpr hn

theorem band_lower (c : LogSpec) (d : ℕ) (b : Band)
    (hs : 0<c.scale) (hlog : LogEnclosures c) (hb : bandValid c d b=true)
    (p x y : ℤ) (H : ℕ) (hH : H=max x.natAbs y.natAbs)
    (hlo : b.lower≤H) (hhi : H≤b.upper) :
    1/(H:ℝ)^d≤|(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  have hv : 0<b.lower ∧ b.upper=2*b.lower ∧ rowDet b.r b.s b.t≠0 ∧
      rowValid c d b.lower b.upper b.r=true ∧
      rowValid c d b.lower b.upper b.s=true ∧
      rowValid c d b.lower b.upper b.t=true := by
    simpa only [bandValid,decide_eq_true_eq] using hb
  have hxr : |(x:ℝ)|≤(b.upper:ℝ) := by
    have hn : x.natAbs≤b.upper := (le_max_left _ _).trans (hH ▸ hhi)
    have hc : (x.natAbs:ℝ)≤(b.upper:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
  have hyr : |(y:ℝ)|≤(b.upper:ℝ) := by
    have hn : y.natAbs≤b.upper := (le_max_right _ _).trans (hH ▸ hhi)
    have hc : (y.natAbs:ℝ)≤(b.upper:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
  by_contra hf
  have hsmall := lt_of_not_ge hf
  have hLr : (0:ℝ)<b.lower := by exact_mod_cast hv.1
  have hHr : (0:ℝ)<H := by exact_mod_cast (lt_of_lt_of_le hv.1 hlo)
  have hpow : (b.lower:ℝ)^d≤(H:ℝ)^d := by
    exact pow_le_pow_left₀ (le_of_lt hLr) (by exact_mod_cast hlo) _
  have hform : |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3|≤1/(b.lower:ℝ)^d :=
    hsmall.le.trans (one_div_le_one_div_of_le (pow_pos hLr _) hpow)
  have hz (r : Row) (hr : rowValid c d b.lower b.upper r=true) : dot r p x y=0 := by
    have hq : 0≤r.q := by
      have hprop : 0≤r.q ∧ r.q.natAbs*c.scale+b.upper*(error2 c r+error3 c r)*b.lower^d < c.scale*b.lower^d := by
        simpa only [rowValid,decide_eq_true_eq] using hr
      exact hprop.1
    exact row_integer_zero r p x y (Real.log 2) (Real.log 3)
      ((error2 c r:ℝ)/c.scale) ((error3 c r:ℝ)/c.scale) b.upper
      (1/(b.lower:ℝ)^d) (error2_approx c r hs hq hlog) (error3_approx c r hs hq hlog)
      hxr hyr hform (checked_row_cost c d b.lower b.upper r hs hv.1 hr)
  have hxy := three_rows_force_zero b.r b.s b.t p x y hv.2.2.1
    (hz b.r hv.2.2.2.1) (hz b.s hv.2.2.2.2.1) (hz b.t hv.2.2.2.2.2)
  simp only [hxy.1,hxy.2,Int.natAbs_zero,max_self] at hH
  omega


end FiniteInhomogeneous
