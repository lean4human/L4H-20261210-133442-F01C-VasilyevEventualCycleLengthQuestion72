import Assembly

namespace RhinEnhancement.LogEnclosure


open Finset
open RhinEnhancement.FiniteBound

def floorSum (s D N k : ℕ) : ℕ :=
  ∑ i ∈ range N, 2 * D / ((2 * (k + i) + 1) * s ^ (2 * (k + i) + 1))

theorem floorSum_succ (s D N k : ℕ) :
    floorSum s D (N + 1) k =
      2 * D / ((2 * k + 1) * s ^ (2 * k + 1)) + floorSum s D N (k + 1) := by
  unfold floorSum
  rw [sum_range_succ']
  simp only [Nat.add_zero]
  have hshift :
      (∑ i ∈ range N, 2 * D / ((2 * (k + (i + 1)) + 1) * s ^ (2 * (k + (i + 1)) + 1))) =
      ∑ i ∈ range N, 2 * D / ((2 * (k + 1 + i) + 1) * s ^ (2 * (k + 1 + i) + 1)) := by
    apply sum_congr rfl
    intro i hi
    rw [show k + (i + 1) = k + 1 + i by omega]
  rw [hshift]
  omega

theorem floorLoop_eq_sum (s D N k total : ℕ) :
    floorLoop s D N k (s ^ (2 * k + 1)) total = total + floorSum s D N k := by
  induction N generalizing k total with
  | zero => simp [floorLoop, floorSum]
  | succ N ih =>
    have hpow : s ^ (2 * k + 1) * s * s = s ^ (2 * (k + 1) + 1) := by
      rw [← pow_succ, ← pow_succ]
      congr 1
    rw [floorLoop, hpow, ih, floorSum_succ]
    omega

theorem logFloor_eq_sum (s : ℕ) : logFloor s = floorSum s scale terms 0 := by
  simpa only [logFloor, Nat.mul_zero, Nat.zero_add, pow_one] using
    floorLoop_eq_sum s scale terms 0 0

theorem cast_div_upper (m n : ℕ) (hn : 0 < n) :
    (m : ℝ) / n ≤ (m / n : ℕ) + 1 := by
  have hnat : m < (m / n + 1) * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hreal : (m : ℝ) < ((m / n : ℕ) + 1) * n := by exact_mod_cast hnat
  exact ((div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr hreal).le

noncomputable def realSeries (s N : ℕ) : ℝ :=
  ∑ i ∈ range N, 2 / (((2 * i + 1 : ℕ) : ℝ) * (s : ℝ) ^ (2 * i + 1))

theorem floorSum_real_bounds (s D N : ℕ) (hs : 2 ≤ s) (hD : 0 < D) :
    (floorSum s D N 0 : ℝ) / D ≤ realSeries s N ∧
      realSeries s N ≤ ((floorSum s D N 0 : ℝ) + N) / D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hden (i : ℕ) : 0 < (2 * i + 1) * s ^ (2 * i + 1) := by positivity
  have hlo (i : ℕ) :
      ((2 * D / ((2 * i + 1) * s ^ (2 * i + 1)) : ℕ) : ℝ) ≤
        (D : ℝ) * (2 / (((2 * i + 1 : ℕ) : ℝ) * (s : ℝ) ^ (2 * i + 1))) := by
    have h := (Nat.cast_div_le (m := 2 * D) (n := (2 * i + 1) * s ^ (2 * i + 1)) :
      ((2 * D / ((2 * i + 1) * s ^ (2 * i + 1)) : ℕ) : ℝ) ≤
        ((2 * D : ℕ) : ℝ) / (((2 * i + 1) * s ^ (2 * i + 1) : ℕ) : ℝ))
    push_cast at h
    convert h using 1
    push_cast
    ring
  have hup (i : ℕ) :
      (D : ℝ) * (2 / (((2 * i + 1 : ℕ) : ℝ) * (s : ℝ) ^ (2 * i + 1))) ≤
        ((2 * D / ((2 * i + 1) * s ^ (2 * i + 1)) : ℕ) : ℝ) + 1 := by
    have h := cast_div_upper (2 * D) ((2 * i + 1) * s ^ (2 * i + 1)) (hden i)
    push_cast at h
    convert h using 1
    push_cast
    ring
  have hsumlo := sum_le_sum (s := range N) (fun i _ => hlo i)
  have hsumup := sum_le_sum (s := range N) (fun i _ => hup i)
  have hcast : (floorSum s D N 0 : ℝ) =
      ∑ i ∈ range N, ((2 * D / ((2 * i + 1) * s ^ (2 * i + 1)) : ℕ) : ℝ) := by
    simp only [floorSum, Nat.zero_add, Nat.cast_sum]
  constructor
  · apply (div_le_iff₀ hDr).mpr
    rw [hcast]
    simpa only [realSeries, mul_sum, mul_comm] using hsumlo
  · apply (le_div_iff₀ hDr).mpr
    rw [hcast]
    simpa only [realSeries, mul_sum, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one, mul_comm] using hsumup

theorem realSeries_as_sum (s N : ℕ) (hs : 2 ≤ s) :
    realSeries s N = 2 *
      ∑ i ∈ range N, (1 / (s : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  have hsne : (s : ℝ) ≠ 0 := by positivity
  unfold realSeries
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  rw [one_div_pow]
  have hodd : 2 * (i : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hsne, hodd]

theorem realSeries_log_bounds (s N : ℕ) (hs : 2 ≤ s) :
    realSeries s N ≤ Real.log (((s : ℝ) + 1) / ((s : ℝ) - 1)) ∧
    Real.log (((s : ℝ) + 1) / ((s : ℝ) - 1)) ≤ realSeries s N +
      2 * (s : ℝ) ^ 2 / ((s : ℝ) ^ (2 * N + 1) * ((s : ℝ) ^ 2 - 1)) := by
  have hsr : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hspos : (0 : ℝ) < s := by linarith
  have hsne : (s : ℝ) ≠ 0 := ne_of_gt hspos
  have hx0 : (0 : ℝ) ≤ 1 / s := by positivity
  have hx : (1 : ℝ) / s < 1 := (div_lt_iff₀ hspos).mpr (by linarith)
  have hsm1 : (s : ℝ) - 1 ≠ 0 := by linarith
  have hsm2 : (s : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hden : 1 - (1 : ℝ) / s ≠ 0 := by linarith
  have harg : ((1 + (1 : ℝ) / s) / (1 - (1 : ℝ) / s)) =
      ((s : ℝ) + 1) / ((s : ℝ) - 1) := by
    field_simp [hsne, hsm1, hden]
  have hden2 : (1 - ((1 : ℝ) / s) ^ 2) = ((s : ℝ) ^ 2 - 1) / (s : ℝ) ^ 2 := by
    field_simp [hsne]
  have htail : 2 * (((1 : ℝ) / s) ^ (2 * N + 1) / (1 - ((1 : ℝ) / s) ^ 2)) =
      2 * (s : ℝ) ^ 2 / ((s : ℝ) ^ (2 * N + 1) * ((s : ℝ) ^ 2 - 1)) := by
    rw [one_div_pow, hden2]
    field_simp [hsne, hsm2]
  have hlo := Real.sum_range_le_log_div hx0 hx N
  have hup := Real.log_div_le_sum_range_add hx0 hx N
  rw [harg] at hlo hup
  have hseries := realSeries_as_sum s N hs
  constructor
  · linarith
  · rw [← htail]
    linarith

theorem log_floor_enclosure (s D N : ℕ) (hs : 2 ≤ s) (hD : 0 < D)
    (htail : (2 : ℝ) * (s : ℝ) ^ 2 * D ≤
      (s : ℝ) ^ (2 * N + 1) * ((s : ℝ) ^ 2 - 1)) :
    (floorSum s D N 0 : ℝ) / D ≤ Real.log (((s : ℝ) + 1) / ((s : ℝ) - 1)) ∧
    Real.log (((s : ℝ) + 1) / ((s : ℝ) - 1)) ≤
      ((floorSum s D N 0 : ℝ) + N + 1) / D := by
  have hfloor := floorSum_real_bounds s D N hs hD
  have hlog := realSeries_log_bounds s N hs
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsr : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have htailden : (0 : ℝ) < (s : ℝ) ^ (2 * N + 1) * ((s : ℝ) ^ 2 - 1) :=
    mul_pos (pow_pos (by linarith) _) (by nlinarith)
  have htailone : 2 * (s : ℝ) ^ 2 /
      ((s : ℝ) ^ (2 * N + 1) * ((s : ℝ) ^ 2 - 1)) ≤ 1 / (D : ℝ) := by
    apply (div_le_div_iff₀ htailden hDr).mpr
    simpa only [one_mul] using htail
  constructor
  · exact hfloor.1.trans hlog.1
  · calc
      Real.log (((s : ℝ) + 1) / ((s : ℝ) - 1)) ≤
          realSeries s N + 1 / (D : ℝ) := by linarith [hlog.2, htailone]
      _ ≤ ((floorSum s D N 0 : ℝ) + N) / D + 1 / (D : ℝ) :=
          by linarith [hfloor.2]
      _ = ((floorSum s D N 0 : ℝ) + N + 1) / D := by ring

theorem nat_tail_to_real (s D N : ℕ) (hs : 2 ≤ s)
    (htail : 2 * s * s * D ≤ s ^ (2 * N + 1) * (s * s - 1)) :
    (2 : ℝ) * (s : ℝ) ^ 2 * D ≤
      (s : ℝ) ^ (2 * N + 1) * ((s : ℝ) ^ 2 - 1) := by
  have hss : 1 ≤ s * s := by nlinarith
  have h : ((2 * s * s * D : ℕ) : ℝ) ≤
      ((s ^ (2 * N + 1) * (s * s - 1) : ℕ) : ℝ) := by exact_mod_cast htail
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hss, Nat.cast_one, Nat.cast_ofNat] at h
  convert h using 1 <;> ring

theorem literal_weak_tails :
    2 * 3 * 3 * scale ≤ 3 ^ (2 * terms + 1) * (3 * 3 - 1) ∧
    2 * 2 * 2 * scale ≤ 2 ^ (2 * terms + 1) * (2 * 2 - 1) := by
  unfold scale bits terms
  decide +kernel

theorem literal_upper_gaps :
    log2Upper = log2Lower + terms + 1 ∧ log3Upper = log3Lower + terms + 1 := by
  decide +kernel

theorem log2_bounds :
    (log2Lower : ℝ) / scale ≤ Real.log 2 ∧ Real.log 2 ≤ (log2Upper : ℝ) / scale := by
  have htail := nat_tail_to_real 3 scale terms (by decide) literal_weak_tails.1
  have h := log_floor_enclosure 3 scale terms (by decide)
    (by unfold scale; positivity) htail
  have harg : (((3 : ℝ) + 1) / ((3 : ℝ) - 1)) = 2 := by norm_num
  have hF : floorSum 3 scale terms 0 = log2Lower := by
    rw [← logFloor_eq_sum]
    exact literal_floor_sums.1
  simp only [Nat.cast_ofNat] at h
  rw [harg, hF] at h
  simpa only [literal_upper_gaps.1, Nat.cast_add, Nat.cast_one] using h

theorem log3_bounds :
    (log3Lower : ℝ) / scale ≤ Real.log 3 ∧ Real.log 3 ≤ (log3Upper : ℝ) / scale := by
  have htail := nat_tail_to_real 2 scale terms (by decide) literal_weak_tails.2
  have h := log_floor_enclosure 2 scale terms (by decide)
    (by unfold scale; positivity) htail
  have harg : (((2 : ℝ) + 1) / ((2 : ℝ) - 1)) = 3 := by norm_num
  have hF : floorSum 2 scale terms 0 = log3Lower := by
    rw [← logFloor_eq_sum]
    exact literal_floor_sums.2
  simp only [Nat.cast_ofNat] at h
  rw [harg, hF] at h
  simpa only [literal_upper_gaps.2, Nat.cast_add, Nat.cast_one] using h

theorem actual_log_enclosures : RhinEnhancement.FiniteAssembly.LogEnclosures :=
  ⟨log2_bounds.1, log2_bounds.2, log3_bounds.1, log3_bounds.2⟩

theorem finite_homogeneous (k : ℤ) (p : ℕ) (hp : 0 < p) (hcut : p ≤ 10 ^ 1000) :
    1 / (8163 * (p : ℝ)) ≤ |(k : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3| := by
  exact RhinEnhancement.FiniteAssembly.finite_homogeneous_of_enclosures
    actual_log_enclosures k p hp hcut


end RhinEnhancement.LogEnclosure
