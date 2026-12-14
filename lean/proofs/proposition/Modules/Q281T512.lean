import Global4480
import Q281L.LemmaS

/-!
# Q281 round 5: the integer form of T512, from `Global4480.logarithm_lower_bound`

`Q281L.T512Int` (used as a hypothesis by every core module of round 5) says
`3^a ≤ (a+c)^5·(2^c − 3^a)` when `3^a < 2^c`, and `2^c ≤ (a+c)^5·(3^a − 2^c)` when `2^c < 3^a` (`c ≥ 1`).

Proof: with `H = max c a ≥ 2`, the linear-forms bound of `Global4480` gives `H^(-112/25) ≤ |c log 2 − a log 3|`;
the right side is `log(x/y) ≤ x/y − 1 = (x − y)/y` for `{x, y} = {2^c, 3^a}`, `y < x`; so `y ≤ H^(112/25)(x − y)
≤ (a + c)^5 (x − y)`.  The cases `max c a ≤ 1` are checked by hand.

This is the only module of round 5 that needs Mathlib (built at the receipt's pin, Lean 4.30.0-rc2).
-/

namespace Q281L

/-- `y < x`, `H ≥ 1` and `H^(-112/25) ≤ |log x − log y|` give `y ≤ H^5 (x − y)`. -/
theorem t512_key (x y H : ℝ) (hy : 0 < y) (hxy : y < x) (hH : 1 ≤ H)
    (h : H ^ (-(112/25:ℝ)) ≤ |Real.log x - Real.log y|) : y ≤ H ^ (5:ℕ) * (x - y) := by
  have hx : 0 < x := lt_trans hy hxy
  have hl : Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx.ne' hy.ne').symm
  have hpos : 0 < Real.log (x / y) := Real.log_pos ((one_lt_div hy).mpr hxy)
  rw [hl, abs_of_pos hpos] at h
  have h2 : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hH0 : 0 < H := lt_of_lt_of_le one_pos hH
  have hr : 0 < H ^ (112/25:ℝ) := Real.rpow_pos_of_pos hH0 _
  rw [Real.rpow_neg hH0.le] at h
  have h3 : (H ^ (112/25:ℝ))⁻¹ ≤ (x - y) / y := by
    have e : x / y - 1 = (x - y) / y := by field_simp
    linarith
  rw [le_div_iff₀ hy, inv_mul_le_iff₀ hr] at h3
  have h5 : H ^ (112/25:ℝ) ≤ H ^ (5:ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have e5 : H ^ (5:ℝ) = H ^ (5:ℕ) := by exact_mod_cast Real.rpow_natCast H 5
  rw [e5] at h5
  calc y ≤ H ^ (112/25:ℝ) * (x - y) := h3
    _ ≤ H ^ (5:ℕ) * (x - y) := mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 hxy.le)

/-- one direction of `T512Int`, from the real inequality -/
theorem t512_dir (y x H s : ℕ) (hy : 0 < y) (hxy : y < x) (hH : 1 ≤ H) (hHs : H ≤ s)
    (h : (H:ℝ) ^ (-(112/25:ℝ)) ≤ |Real.log (x:ℝ) - Real.log (y:ℝ)|) : y ≤ s ^ 5 * (x - y) := by
  have hk := t512_key (x:ℝ) (y:ℝ) (H:ℝ) (by exact_mod_cast hy) (by exact_mod_cast hxy)
    (by exact_mod_cast hH) h
  have hs : ((H:ℝ)) ^ (5:ℕ) ≤ ((s:ℝ)) ^ (5:ℕ) := by
    have : (H:ℝ) ≤ (s:ℝ) := by exact_mod_cast hHs
    gcongr
  have hfin : (y:ℝ) ≤ ((s ^ 5 * (x - y) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hxy.le, Nat.cast_pow]
    calc (y:ℝ) ≤ (H:ℝ) ^ (5:ℕ) * ((x:ℝ) - (y:ℝ)) := hk
      _ ≤ (s:ℝ) ^ (5:ℕ) * ((x:ℝ) - (y:ℝ)) :=
          mul_le_mul_of_nonneg_right hs (sub_nonneg.2 (by exact_mod_cast hxy.le))
  exact_mod_cast hfin

/-- **T512 in integer form**, unconditionally (from `Global4480.logarithm_lower_bound`). -/
theorem t512Int : T512Int := by
  intro a c hc
  have hm1 := le_max_left c a
  have hm2 := le_max_right c a
  constructor
  · intro hlt
    by_cases hs : 2 ≤ max c a
    · have hb := Global4480.logarithm_lower_bound 0 (c:ℤ) (-(a:ℤ)) (by simpa using hs)
      have e : max (c:ℤ).natAbs (-(a:ℤ)).natAbs = max c a := by simp
      rw [e] at hb
      apply t512_dir (3 ^ a) (2 ^ c) (max c a) (a + c) (by positivity) hlt
        (by omega) (max_le (by omega) (by omega))
      convert hb using 2
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    · have hc1 : c = 1 := by omega
      have ha : a = 0 ∨ a = 1 := by omega
      subst hc1
      rcases ha with rfl | rfl
      · decide
      · exact absurd hlt (by decide)
  · intro hlt
    by_cases hs : 2 ≤ max c a
    · have hb := Global4480.logarithm_lower_bound 0 (-(c:ℤ)) (a:ℤ) (by simpa using hs)
      have e : max (-(c:ℤ)).natAbs (a:ℤ).natAbs = max c a := by simp
      rw [e] at hb
      apply t512_dir (2 ^ c) (3 ^ a) (max c a) (a + c) (by positivity) hlt
        (by omega) (max_le (by omega) (by omega))
      convert hb using 2
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    · have hc1 : c = 1 := by omega
      have ha : a = 0 ∨ a = 1 := by omega
      subst hc1
      rcases ha with rfl | rfl
      · exact absurd hlt (by decide)
      · decide

end Q281L
