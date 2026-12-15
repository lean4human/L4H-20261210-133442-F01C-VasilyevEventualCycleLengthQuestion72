import CertificateModel

namespace FiniteInhomogeneous

def wideBandValid (c : LogSpec) (d : ℕ) (b : Band) : Bool :=
  decide (0 < b.lower ∧ b.lower ≤ b.upper ∧ rowDet b.r b.s b.t≠0 ∧
    rowValid c d b.lower b.upper b.r=true ∧
    rowValid c d b.lower b.upper b.s=true ∧
    rowValid c d b.lower b.upper b.t=true)

theorem wide_band_lower (c : LogSpec) (d : ℕ) (b : Band)
    (hs : 0 < c.scale) (hlog : LogEnclosures c) (hb : wideBandValid c d b=true)
    (p x y : ℤ) (H : ℕ) (hH : H=max x.natAbs y.natAbs)
    (hlo : b.lower ≤ H) (hhi : H ≤ b.upper) :
    1/(H:ℝ)^d ≤ |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  have hv : 0 < b.lower ∧ b.lower ≤ b.upper ∧ rowDet b.r b.s b.t≠0 ∧
      rowValid c d b.lower b.upper b.r=true ∧
      rowValid c d b.lower b.upper b.s=true ∧
      rowValid c d b.lower b.upper b.t=true := by
    simpa only [wideBandValid,decide_eq_true_eq] using hb
  have hxr : |(x:ℝ)| ≤ (b.upper:ℝ) := by
    have hn : x.natAbs ≤ b.upper := (le_max_left _ _).trans (hH ▸ hhi)
    have hc : (x.natAbs:ℝ) ≤ (b.upper:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
  have hyr : |(y:ℝ)| ≤ (b.upper:ℝ) := by
    have hn : y.natAbs ≤ b.upper := (le_max_right _ _).trans (hH ▸ hhi)
    have hc : (y.natAbs:ℝ) ≤ (b.upper:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
  by_contra hf
  have hsmall := lt_of_not_ge hf
  have hLr : (0:ℝ) < b.lower := by exact_mod_cast hv.1
  have hHr : (0:ℝ) < H := by exact_mod_cast (lt_of_lt_of_le hv.1 hlo)
  have hpow : (b.lower:ℝ)^d ≤ (H:ℝ)^d := by
    exact pow_le_pow_left₀ (le_of_lt hLr) (by exact_mod_cast hlo) _
  have hform : |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| ≤ 1/(b.lower:ℝ)^d :=
    hsmall.le.trans (one_div_le_one_div_of_le (pow_pos hLr _) hpow)
  have hz (r : Row) (hr : rowValid c d b.lower b.upper r=true) : dot r p x y=0 := by
    have hq : 0 ≤ r.q := by
      have hprop : 0 ≤ r.q ∧ r.q.natAbs*c.scale+b.upper*(error2 c r+error3 c r)*b.lower^d  <  c.scale*b.lower^d := by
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


def chainValid (start : ℕ) : List Band → Bool
  | [] => true
  | b::bs => decide (b.lower ≤ start ∧ start ≤ b.upper) && chainValid (b.upper+1) bs

def endBound (start : ℕ) : List Band → ℕ
  | [] => start-1
  | b::bs => endBound (b.upper+1) bs

theorem coverage_of_chain (bs : List Band) :
    ∀ start, 0 < start → chainValid start bs=true →
    ∀ H, start ≤ H → H ≤ endBound start bs →
      ∃ b∈bs, b.lower ≤ H ∧ H ≤ b.upper := by
  induction bs with
  | nil =>
    intro start hs hc H hlow hhigh
    simp only [endBound] at hhigh
    omega
  | cons b bs ih =>
    intro start hs hc H hlow hhigh
    have hp : (b.lower ≤ start ∧ start ≤ b.upper) ∧ chainValid (b.upper+1) bs=true := by
      simpa only [chainValid,Bool.and_eq_true,decide_eq_true_eq] using hc
    by_cases hH : H ≤ b.upper
    · exact ⟨b,by simp,hp.1.1.trans hlow,hH⟩
    · have hnext : b.upper+1 ≤ H := by omega
      have he : H ≤ endBound (b.upper+1) bs := by simpa only [endBound] using hhigh
      obtain ⟨c,hc,hcL,hcU⟩ := ih (b.upper+1) (by omega) hp.2 H hnext he
      exact ⟨c,List.mem_cons_of_mem b hc,hcL,hcU⟩


end FiniteInhomogeneous
