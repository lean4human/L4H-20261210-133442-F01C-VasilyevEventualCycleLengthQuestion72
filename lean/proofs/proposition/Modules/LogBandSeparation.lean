import Mathlib
import FiniteBandCertificate

/-! An exact rational-approximant bridge for finite homogeneous log bounds.
There is no assumed continued-fraction best-approximation theorem here.
Analytic log enclosures and a literal band certificate remain explicit. -/
namespace RhinEnhancement.LogBandSeparation

theorem determinant_ne_zero {a q p : ℕ} (k : ℤ)
    (hcop : Nat.Coprime a q) (hp : 0 < p) (hpq : p < q) :
    k*(q : ℤ)-(p : ℤ)*(a : ℤ) ≠ 0 := by
  intro he
  have hd : (q : ℤ) ∣ (p : ℤ)*(a : ℤ) := by
    refine ⟨k,?_⟩
    nlinarith
  have hnat : q ∣ p*a := by exact_mod_cast hd
  have hqp : q ∣ p := hcop.symm.dvd_of_dvd_mul_right hnat
  have hle := Nat.le_of_dvd hp hqp
  omega

theorem determinant_abs_ge_one {a q p : ℕ} (k : ℤ)
    (hcop : Nat.Coprime a q) (hp : 0 < p) (hpq : p < q) :
    1 ≤ |(k : ℝ)*(q : ℝ)-(p : ℝ)*(a : ℝ)| := by
  have hn := determinant_ne_zero k hcop hp hpq
  have h : (1 : ℤ) ≤ |k*(q : ℤ)-(p : ℤ)*(a : ℤ)| := by
    have hpos := abs_pos.mpr hn
    omega
  exact_mod_cast h

theorem real_band_lower {a q p M U : ℕ} (k : ℤ)
    {l2 l3 L eps c : ℝ}
    (hcop : Nat.Coprime a q) (hM : 0 < M) (hMp : M ≤ p)
    (hpU : p ≤ U) (hUq : U < q)
    (hL : 0 < L) (hl2 : L ≤ l2) (heps : 0 ≤ eps)
    (happrox : |(q : ℝ)*l3-(a : ℝ)*l2| ≤ eps)
    (hc : 0 < c) (hcert : c*(q : ℝ) ≤ (M : ℝ)*(L-(U : ℝ)*eps)) :
    c ≤ (p : ℝ)*|(k : ℝ)*l2-(p : ℝ)*l3| := by
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hpr : (0 : ℝ) ≤ p := by positivity
  have hdet := determinant_abs_ge_one k hcop hp (by omega : p < q)
  have hl2pos : 0 ≤ l2 := by linarith
  have hid : ((k : ℝ)*(q : ℝ)-(p : ℝ)*(a : ℝ))*l2 =
      (q : ℝ)*((k : ℝ)*l2-(p : ℝ)*l3)+
      (p : ℝ)*((q : ℝ)*l3-(a : ℝ)*l2) := by ring
  have htri := abs_add_le ((q : ℝ)*((k : ℝ)*l2-(p : ℝ)*l3))
    ((p : ℝ)*((q : ℝ)*l3-(a : ℝ)*l2))
  rw [←hid,abs_mul,abs_mul,abs_mul,abs_of_nonneg hl2pos,
    abs_of_nonneg (le_of_lt hpqr),abs_of_nonneg hpr] at htri
  have herr : (p : ℝ)*eps ≤ (U : ℝ)*eps := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpU) heps
  have hpay := mul_le_mul_of_nonneg_left happrox hpr
  have hdll := mul_le_mul_of_nonneg_right hdet hl2pos
  have hlow : L-(U : ℝ)*eps ≤
      (q : ℝ)*|(k : ℝ)*l2-(p : ℝ)*l3| := by nlinarith
  have hbpos : 0 ≤ L-(U : ℝ)*eps := by
    by_contra hn
    have hneg : L-(U : ℝ)*eps ≤ 0 := le_of_lt (lt_of_not_ge hn)
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hMr.le hneg
    nlinarith [mul_pos hc hpqr]
  have hscale : (M : ℝ)*(L-(U : ℝ)*eps) ≤
      (p : ℝ)*(L-(U : ℝ)*eps) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMp) hbpos
  have htimes := mul_le_mul_of_nonneg_left hlow hpr
  have hfinal : c*(q : ℝ) ≤
      ((p : ℝ)*|(k : ℝ)*l2-(p : ℝ)*l3|)*(q : ℝ) := by nlinarith
  exact (mul_le_mul_iff_right₀ hpqr).mp (by simpa only [mul_comm] using hfinal)

theorem homogeneous_log_band {a q p M U : ℕ} (k : ℤ)
    {L eps c : ℝ}
    (hcop : Nat.Coprime a q) (hM : 0 < M) (hMp : M ≤ p)
    (hpU : p ≤ U) (hUq : U < q)
    (hL : 0 < L) (hl2 : L ≤ Real.log 2) (heps : 0 ≤ eps)
    (happrox : |(q : ℝ)*Real.log 3-(a : ℝ)*Real.log 2| ≤ eps)
    (hc : 0 < c) (hcert : c*(q : ℝ) ≤ (M : ℝ)*(L-(U : ℝ)*eps)) :
    c/(p : ℝ) ≤ |(k : ℝ)*Real.log 2-(p : ℝ)*Real.log 3| := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  apply (div_le_iff₀ hp).mpr
  simpa only [mul_comm] using real_band_lower k hcop hM hMp hpU hUq
    hL hl2 heps happrox hc hcert

theorem log_two_ge_two_thirds : (2/3 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith


end RhinEnhancement.LogBandSeparation
