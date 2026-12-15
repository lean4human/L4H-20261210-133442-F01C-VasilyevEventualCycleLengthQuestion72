import FiniteBandCertificate
import LogBandSeparation

namespace RhinEnhancement.FiniteAssembly
open RhinEnhancement.FiniteBound
open RhinEnhancement.LogBandSeparation

def LogEnclosures : Prop :=
  (log2Lower:ℝ)/(scale:ℝ)≤Real.log 2 ∧
    Real.log 2≤(log2Upper:ℝ)/(scale:ℝ) ∧
    (log3Lower:ℝ)/(scale:ℝ)≤Real.log 3 ∧
    Real.log 3≤(log3Upper:ℝ)/(scale:ℝ)

theorem scale_pos : 0<scale := by unfold scale;positivity
theorem denominator_pos : 0<constantDenominator := by decide
theorem log2_lower_pos : 0<log2Lower := by decide

theorem coprime_of_unit_det {a q ap qp : ℕ}
    (h : a*qp+1=ap*q ∨ a*qp=ap*q+1) : Nat.Coprime a q := by
  have h0 : Nat.gcd a q ∣ a*qp := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a q) qp
  have h1 : Nat.gcd a q ∣ ap*q := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a q) ap
  have hd : Nat.gcd a q ∣ 1 := by
    rcases h with h|h
    · have hd := Nat.dvd_sub h1 h0
      rw [←h,Nat.add_sub_cancel_left] at hd
      exact hd
    · have hd := Nat.dvd_sub h0 h1
      rw [h,Nat.add_sub_cancel_left] at hd
      exact hd
  exact Nat.dvd_one.mp hd

theorem row_log_approximation (r : BandRow) (hlog : LogEnclosures) :
    |(r.state.q:ℝ)*Real.log 3-(r.state.a:ℝ)*Real.log 2|≤
      (epsilonNumerator r:ℝ)/(scale:ℝ) := by
  rcases hlog with ⟨h2lo,h2hi,h3lo,h3hi⟩
  have hs : (0:ℝ)<scale := by exact_mod_cast scale_pos
  have h2lo' := (div_le_iff₀ hs).mp h2lo
  have h2hi' := (le_div_iff₀ hs).mp h2hi
  have h3lo' := (div_le_iff₀ hs).mp h3lo
  have h3hi' := (le_div_iff₀ hs).mp h3hi
  have hlo := mul_le_mul_of_nonneg_left h3lo' (Nat.cast_nonneg r.state.q : (0:ℝ)≤r.state.q)
  have hlo2 := mul_le_mul_of_nonneg_left h2hi' (Nat.cast_nonneg r.state.a : (0:ℝ)≤r.state.a)
  have hhi := mul_le_mul_of_nonneg_left h3hi' (Nat.cast_nonneg r.state.q : (0:ℝ)≤r.state.q)
  have hhi2 := mul_le_mul_of_nonneg_left h2lo' (Nat.cast_nonneg r.state.a : (0:ℝ)≤r.state.a)
  have hdlo : r.state.a*log2Upper≤epsilonNumerator r+r.state.q*log3Lower := by
    exact (Nat.dist_tri_left (r.state.q*log3Lower) (r.state.a*log2Upper)).trans
      (Nat.add_le_add_right (le_max_left _ _) _)
  have hdhi : r.state.q*log3Upper≤epsilonNumerator r+r.state.a*log2Lower := by
    exact (Nat.dist_tri_left' (r.state.q*log3Upper) (r.state.a*log2Lower)).trans
      (Nat.add_le_add_right (le_max_right _ _) _)
  have hdlor : (r.state.a:ℝ)*log2Upper≤(epsilonNumerator r:ℝ)+(r.state.q:ℝ)*log3Lower := by
    exact_mod_cast hdlo
  have hdhir : (r.state.q:ℝ)*log3Upper≤(epsilonNumerator r:ℝ)+(r.state.a:ℝ)*log2Lower := by
    exact_mod_cast hdhi
  apply (le_div_iff₀ hs).mpr
  rw [←abs_of_pos hs,←abs_mul]
  apply abs_le.mpr
  constructor <;> nlinarith only [hlo,hlo2,hhi,hhi2,hdlor,hdhir]

theorem row_real_certificate (r : BandRow) (hr : r∈rows) :
    (1/(constantDenominator:ℝ))*(r.state.q:ℝ)≤
      (r.M:ℝ)*((log2Lower:ℝ)/(scale:ℝ)-
        (2*r.M:ℝ)*((epsilonNumerator r:ℝ)/(scale:ℝ))) := by
  rcases checked_numeric_row r hr with ⟨_,_,_,hm,hc⟩
  have hs : (0:ℝ)<scale := by exact_mod_cast scale_pos
  have hC : (0:ℝ)<constantDenominator := by exact_mod_cast denominator_pos
  have hcast : (scale:ℝ)*(r.state.q:ℝ)≤
      (constantDenominator:ℝ)*(r.M:ℝ)*((log2Lower-2*r.M*epsilonNumerator r:ℕ):ℝ) := by
    exact_mod_cast hc
  rw [Nat.cast_sub (Nat.le_of_lt hm)] at hcast
  push_cast at hcast
  calc
    _=(r.state.q:ℝ)/(constantDenominator:ℝ) := by ring
    _≤((r.M:ℝ)*((log2Lower:ℝ)-(2*r.M:ℝ)*(epsilonNumerator r:ℝ)))/(scale:ℝ) := by
      apply (div_le_div_iff₀ hC hs).mpr
      nlinarith only [hcast]
    _=_ := by ring

theorem exists_checked_row (p : ℕ) (hp : 0<p) (hbound : p≤2^bandCount) :
    ∃ r∈rows, r.M≤p ∧ p≤2*r.M := by
  have hbc : 0<bandCount := by decide
  have hj : ∃ j<bandCount, (2:ℕ)^j≤p ∧ p≤2*2^j := by
    by_cases h1 : p=1
    · refine ⟨0,hbc,?_⟩
      simp [h1]
    have hn : p-1≠0 := by omega
    refine ⟨Nat.log 2 (p-1),Nat.log_lt_of_lt_pow hn (by omega),?_⟩
    have hlow := Nat.pow_log_le_self 2 hn
    have hhigh := Nat.lt_pow_succ_log_self (by decide : 1<2) (p-1)
    rw [pow_succ] at hhigh
    omega
  rcases hj with ⟨j,hj,hlo,hhi⟩
  have hm : (2:ℕ)^j∈rows.map BandRow.M := by
    rw [selected_rows_cover]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  exact ⟨r,hr,he.symm ▸ hlo,he.symm ▸ hhi⟩

theorem finite_homogeneous_of_enclosures (hlog : LogEnclosures)
    (k : ℤ) (p : ℕ) (hp : 0<p) (hcut : p≤10^1000) :
    1/(8163*(p:ℝ))≤|(k:ℝ)*Real.log 2-(p:ℝ)*Real.log 3| := by
  obtain ⟨r,hr,hMp,hpU⟩ := exists_checked_row p hp (hcut.trans cutoff_covered)
  rcases checked_numeric_row r hr with ⟨hM,hUq,hdet,_,_⟩
  have hcop := coprime_of_unit_det hdet
  have hs : (0:ℝ)<scale := by exact_mod_cast scale_pos
  have hC : (0:ℝ)<constantDenominator := by exact_mod_cast denominator_pos
  have hL : (0:ℝ)<(log2Lower:ℝ)/(scale:ℝ) :=
    div_pos (by exact_mod_cast log2_lower_pos) hs
  have h := homogeneous_log_band k hcop hM hMp hpU hUq hL hlog.1
    (div_nonneg (Nat.cast_nonneg _) hs.le : (0:ℝ)≤(epsilonNumerator r:ℝ)/(scale:ℝ))
    (row_log_approximation r hlog) (one_div_pos.mpr hC : (0:ℝ)<1/(constantDenominator:ℝ))
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using row_real_certificate r hr)
  simpa only [constantDenominator,div_div,Nat.cast_ofNat] using h

end RhinEnhancement.FiniteAssembly

