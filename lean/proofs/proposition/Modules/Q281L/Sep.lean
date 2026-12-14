import Q281L.Plain

/-!
# Q281 round 5: generalized separation (T512Int on differences of near-resonant exponents)

If `3^d1 < 2^N1 < 2·3^d1`, `3^d2 < 2^N2 < 2·3^d2`, `d2 < d1`, and both relative gaps are at most `1/W`
(`(2^Ni - 3^di)·W ≤ 2^Ni`), then `W < 4·((d1-d2) + (N1-N2))^5`.
-/

namespace Q281L

open Q281Gaps

theorem gen_sep (h512 : T512Int) (d1 d2 N1 N2 W : Nat) (hd : d2 < d1)
    (h1a : 3 ^ d1 < 2 ^ N1) (h1b : 2 ^ N1 < 2 * 3 ^ d1) (h2a : 3 ^ d2 < 2 ^ N2) (h2b : 2 ^ N2 < 2 * 3 ^ d2)
    (hW1 : (2 ^ N1 - 3 ^ d1) * W ≤ 2 ^ N1) (hW2 : (2 ^ N2 - 3 ^ d2) * W ≤ 2 ^ N2) :
    W < 4 * ((d1 - d2) + (N1 - N2)) ^ 5 := by
  obtain ⟨e, rfl⟩ : ∃ e, d1 = d2 + e := ⟨d1 - d2, by omega⟩
  have he : 1 ≤ e := by omega
  have h3e : 3 ≤ 3 ^ e := by
    calc 3 = 3 ^ 1 := rfl
      _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he
  have hN : N2 < N1 := by
    have h3 : 3 * 3 ^ d2 ≤ 3 ^ (d2 + e) := by
      rw [Nat.pow_add, Nat.mul_comm 3 (3 ^ d2)]; exact Nat.mul_le_mul_left _ h3e
    have : 2 ^ N2 < 2 ^ N1 := by omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
  obtain ⟨f, rfl⟩ : ∃ f, N1 = N2 + f := ⟨N1 - N2, by omega⟩
  have hf : 1 ≤ f := by omega
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hne : 3 ^ e ≠ 2 ^ f := three_pow_ne_two_pow e f he
  have hT := h512 e f hf
  have h2f : 2 ≤ 2 ^ f := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hf
  rw [Nat.pow_add 3 d2 e, Nat.pow_add 2 N2 f] at h1a h1b hW1
  generalize ha : 3 ^ d2 = a at *
  generalize hp : 2 ^ N2 = p at *
  generalize hX : 3 ^ e = X at *
  generalize hY : 2 ^ f = Y at *
  generalize hK : (e + f) ^ 5 = K at *
  have hX1 : 1 ≤ X := by omega
  -- Y < 2X
  have hY2 : Y < 2 * X := by
    have : a * X < p * X := Nat.mul_lt_mul_of_pos_right h2a (by omega)
    have : p * Y < p * (2 * X) := by
      calc p * Y < 2 * (a * X) := h1b
        _ ≤ 2 * (p * X) := by omega
        _ = p * (2 * X) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left this
  -- the identity Y·(p - a) + a·Y = p·Y
  have e1 : Y * (p - a) + a * Y = p * Y := by
    have hle : Y * a ≤ Y * p := Nat.mul_le_mul_left _ (Nat.le_of_lt h2a)
    rw [Nat.mul_sub, Nat.mul_comm a Y, Nat.mul_comm p Y]; omega
  have hpa : p * Y < a * (2 * Y) := by
    calc p * Y < (2 * a) * Y := Nat.mul_lt_mul_of_pos_right h2b (by omega)
      _ = a * (2 * Y) := by ac_rfl
  have hKpos : 0 < K := by rw [← hK]; exact Nat.pow_pos (by omega)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- X < Y
    have hB := hT.1 hlt
    have hAXY : a * X ≤ a * Y := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
    have hms : a * (Y - X) = a * Y - a * X := Nat.mul_sub a Y X
    have hW1' : (Y * (p - a) + a * (Y - X)) * W ≤ p * Y := by
      have e2 : p * Y - a * X = Y * (p - a) + a * (Y - X) := by
        rw [hms]
        generalize p * Y = PY at *
        generalize a * X = AX at *
        generalize a * Y = AY at *
        generalize Y * (p - a) = YD at *
        omega
      rw [← e2]; exact hW1
    rw [Nat.add_mul] at hW1'
    have h4 : a * (Y - X) * W ≤ p * Y := Nat.le_trans (Nat.le_add_left _ _) hW1'
    have h5 : a * ((Y - X) * W) < a * (2 * Y) := by
      calc a * ((Y - X) * W) = a * (Y - X) * W := by ac_rfl
        _ ≤ p * Y := h4
        _ < a * (2 * Y) := hpa
    have h6 : (Y - X) * W < 2 * Y := Nat.lt_of_mul_lt_mul_left h5
    have h7 : X * W < X * (4 * K) := by
      calc X * W ≤ K * (Y - X) * W := Nat.mul_le_mul_right _ hB
        _ = K * ((Y - X) * W) := by ac_rfl
        _ < K * (2 * (2 * X)) := by
          apply Nat.mul_lt_mul_of_pos_left _ hKpos
          omega
        _ = X * (4 * K) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left h7
  · -- Y < X
    have hB := hT.2 hgt
    have hAYX : a * Y ≤ a * X := Nat.mul_le_mul_left _ (Nat.le_of_lt hgt)
    have hms : a * (X - Y) = a * X - a * Y := Nat.mul_sub a X Y
    have e2 : Y * (p - a) = (p * Y - a * X) + a * (X - Y) := by
      rw [hms]
      generalize p * Y = PY at *
      generalize a * X = AX at *
      generalize a * Y = AY at *
      generalize Y * (p - a) = YD at *
      omega
    have h4 : a * (X - Y) * W ≤ p * Y := by
      have h0 : Y * (p - a) * W ≤ Y * p := by
        calc Y * (p - a) * W = Y * ((p - a) * W) := by ac_rfl
          _ ≤ Y * p := Nat.mul_le_mul_left _ hW2
      rw [e2, Nat.add_mul, Nat.mul_comm Y p] at h0
      exact Nat.le_trans (Nat.le_add_left _ _) h0
    have h5 : a * ((X - Y) * W) < a * (2 * Y) := by
      calc a * ((X - Y) * W) = a * (X - Y) * W := by ac_rfl
        _ ≤ p * Y := h4
        _ < a * (2 * Y) := hpa
    have h6 : (X - Y) * W < 2 * Y := Nat.lt_of_mul_lt_mul_left h5
    have h7 : Y * W < Y * (2 * K) := by
      calc Y * W ≤ K * (X - Y) * W := Nat.mul_le_mul_right _ hB
        _ = K * ((X - Y) * W) := by ac_rfl
        _ < K * (2 * Y) := Nat.mul_lt_mul_of_pos_left h6 hKpos
        _ = Y * (2 * K) := by ac_rfl
    have := Nat.lt_of_mul_lt_mul_left h7
    omega

end Q281L
