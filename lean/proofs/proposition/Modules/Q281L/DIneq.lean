import Q281L.DClass

/-!
# Q281 round 5: bit lengths, the detour length, and the master inequalities

* `blen x = log2 x + 1` (so `2^(blen x - 1) ≤ x < 2^(blen x)` for `x ≥ 1`); `bdet w = bL (blen w)` with
  `bL L = (3L + 38)/8`.
* `pow3_ge`: `2^(K + K/2) ≤ 3^K`; hence `3^K ≤ 2^(K+c) → K ≤ 2c+1` (`le_of_pow3`).
* master inequalities, all for `L ≥ 102` (base cases by `decide`, then steps of 8 or 1):
  `master1` (class R'), `master2` (Lemma S above a detour bottom), `master5` (`1944 L^5 < 2^(L-1)`),
  `master6` (`3888 (6L+1)^5 + 4 ≤ 2^(L-1)`), and `master7` (`(3888 K^5 + 4)·2^K < 2^40·3^K` for every `K`).
* `cand_bound`: a candidate at level `d` has `w ≤ 1944·d^5` (T512Int); `cand_sep`: two candidates at levels
  `d2 < d1` have `min(w1, w2) < 3888 (d1 - d2)^5 + 4` (generalized separation `gen_sep`).
-/

namespace Q281L

open Q281Gaps

/-- bit length -/
def blen (x : Nat) : Nat := Nat.log2 x + 1

theorem blen_lt (x : Nat) : x < 2 ^ blen x := Nat.lt_log2_self

theorem pow_blen_le (x : Nat) (hx : 1 ≤ x) : 2 ^ (blen x - 1) ≤ x := by
  unfold blen; simp only [Nat.add_sub_cancel]; exact Nat.log2_self_le (by omega)

theorem lt_of_pow2_lt (a b : Nat) (h : 2 ^ a < 2 ^ b) : a < b := (Nat.pow_lt_pow_iff_right (by decide)).1 h

theorem le_of_pow2_le (a b : Nat) (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  rcases Nat.lt_or_ge b a with h' | h'
  · have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).2 h'; omega
  · exact h'

/-- `2^a ≤ x → a < blen x` -/
theorem blen_gt (x a : Nat) (h : 2 ^ a ≤ x) : a < blen x :=
  lt_of_pow2_lt _ _ (Nat.lt_of_le_of_lt h (blen_lt x))

/-- `x < 2^a → blen x ≤ a` (for `x ≥ 1`) -/
theorem blen_le (x a : Nat) (hx : 1 ≤ x) (h : x < 2 ^ a) : blen x ≤ a := by
  have := pow_blen_le x hx
  have := lt_of_pow2_lt _ _ (Nat.lt_of_le_of_lt this h)
  have : 1 ≤ blen x := by unfold blen; omega
  omega

theorem blen_mono (x y : Nat) (hx : 1 ≤ x) (h : x ≤ y) : blen x ≤ blen y :=
  blen_le x _ hx (Nat.lt_of_le_of_lt h (blen_lt y))

/-- the detour length as a function of the bit length -/
def bL (L : Nat) : Nat := (3 * L + 38) / 8

theorem bdet_eq (w : Nat) : bdet w = bL (blen w) := rfl

theorem bL_add8 (L : Nat) : bL (L + 8) = bL L + 3 := by unfold bL; omega

/-- `2^(K + K/2) ≤ 3^K` -/
theorem pow3_ge (K : Nat) : 2 ^ (K + K / 2) ≤ 3 ^ K := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 2 ∧ K = 2 * m + r := ⟨K / 2, K % 2, Nat.mod_lt _ (by decide), by omega⟩
  have e1 : 2 * m + r + (2 * m + r) / 2 = 3 * m + r := by omega
  rw [e1, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  have h1 : (2 ^ 3) ^ m ≤ (3 ^ 2) ^ m := Nat.pow_le_pow_left (by decide) m
  have h2 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide) r
  exact Nat.mul_le_mul h1 h2

theorem le_of_pow3 (K c : Nat) (h : 3 ^ K ≤ 2 ^ (K + c)) : K ≤ 2 * c + 1 := by
  have := le_of_pow2_le _ _ (Nat.le_trans (pow3_ge K) h)
  omega

/-- `2^K·v ≥ 3^K·p` gives `v ≥ 2^(K/2)·p` -/
theorem grow_half (K p v : Nat) (h : 3 ^ K * p ≤ 2 ^ K * v) : 2 ^ (K / 2) * p ≤ v := by
  have h1 : 2 ^ K * (2 ^ (K / 2) * p) ≤ 2 ^ K * v := by
    calc 2 ^ K * (2 ^ (K / 2) * p) = 2 ^ (K + K / 2) * p := by rw [Nat.pow_add, Nat.mul_assoc]
      _ ≤ 3 ^ K * p := Nat.mul_le_mul_right _ (pow3_ge K)
      _ ≤ 2 ^ K * v := h
  exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))

/-! ## master inequalities -/

theorem master1 (L : Nat) (hL : 102 ≤ L) :
    2 ^ (bL L + 4) * (4 * (6 * bL L + 18) ^ 5 + 1) ≤ 2 ^ (L - 2) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ L = 102 + r + 8 * q :=
    ⟨(L - 102) / 8, (L - 102) % 8, Nat.mod_lt _ (by decide), by omega⟩
  clear hL
  induction q with
  | zero =>
    have : ∀ r, r < 8 → 2 ^ (bL (102 + r + 8 * 0) + 4) * (4 * (6 * bL (102 + r + 8 * 0) + 18) ^ 5 + 1)
        ≤ 2 ^ (102 + r + 8 * 0 - 2) := by unfold bL; decide
    exact this r hr
  | succ q ih =>
    have e1 : 102 + r + 8 * (q + 1) = (102 + r + 8 * q) + 8 := by omega
    have e2 : 102 + r + 8 * q + 8 - 2 = (102 + r + 8 * q - 2) + 8 := by omega
    rw [e1, bL_add8, e2, Nat.pow_add (2) (102 + r + 8 * q - 2) 8]
    generalize bL (102 + r + 8 * q) = b at ih ⊢
    generalize 2 ^ (102 + r + 8 * q - 2) = P at ih ⊢
    have h1 : (6 * (b + 3) + 18) ^ 5 ≤ 2 ^ 5 * (6 * b + 18) ^ 5 := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) 5
    have e3 : 2 ^ (b + 3 + 4) = 2 ^ (b + 4) * 2 ^ 3 := by rw [← Nat.pow_add]
    rw [e3]
    generalize 2 ^ (b + 4) = B at ih ⊢
    generalize (6 * b + 18) ^ 5 = X at ih h1
    generalize (6 * (b + 3) + 18) ^ 5 = Y at h1 ⊢
    have h2 : 2 ^ 3 * (4 * Y + 1) ≤ 2 ^ 8 * (4 * X + 1) := by
      have : (2 : Nat) ^ 5 = 32 := rfl
      have : (2 : Nat) ^ 3 = 8 := rfl
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
    calc B * 2 ^ 3 * (4 * Y + 1) = B * (2 ^ 3 * (4 * Y + 1)) := by rw [Nat.mul_assoc]
      _ ≤ B * (2 ^ 8 * (4 * X + 1)) := Nat.mul_le_mul_left _ h2
      _ = B * (4 * X + 1) * 2 ^ 8 := by rw [Nat.mul_comm (2 ^ 8), Nat.mul_assoc]
      _ ≤ P * 2 ^ 8 := Nat.mul_le_mul_right _ ih

theorem master2 (L : Nat) (hL : 102 ≤ L) : 128 * (5 * bL L + 3) ^ 6 + 2 ≤ 2 ^ (L - 2 - bL L) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ L = 102 + r + 8 * q :=
    ⟨(L - 102) / 8, (L - 102) % 8, Nat.mod_lt _ (by decide), by omega⟩
  clear hL
  induction q with
  | zero =>
    have : ∀ r, r < 8 → 128 * (5 * bL (102 + r + 8 * 0) + 3) ^ 6 + 2 ≤
        2 ^ (102 + r + 8 * 0 - 2 - bL (102 + r + 8 * 0)) := by unfold bL; decide
    exact this r hr
  | succ q ih =>
    have hb4 : 4 ≤ bL (102 + r + 8 * q) := by unfold bL; omega
    have hbL : bL (102 + r + 8 * q) ≤ 102 + r + 8 * q - 2 := by unfold bL; omega
    have e1 : 102 + r + 8 * (q + 1) = (102 + r + 8 * q) + 8 := by omega
    rw [e1, bL_add8]
    have e2 : 102 + r + 8 * q + 8 - 2 - (bL (102 + r + 8 * q) + 3) =
        (102 + r + 8 * q - 2 - bL (102 + r + 8 * q)) + 5 := by omega
    rw [e2, Nat.pow_add (2) _ 5]
    generalize bL (102 + r + 8 * q) = b at ih hb4 ⊢
    generalize 2 ^ (102 + r + 8 * q - 2 - b) = P at ih ⊢
    have h9 : 9 * (5 * (b + 3) + 3) ≤ 16 * (5 * b + 3) := by omega
    have h1 : 9 ^ 6 * (5 * (b + 3) + 3) ^ 6 ≤ 16 ^ 6 * (5 * b + 3) ^ 6 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h9 6
    generalize (5 * b + 3) ^ 6 = X at ih h1
    generalize (5 * (b + 3) + 3) ^ 6 = Y at h1 ⊢
    have h2 : Y ≤ 32 * X := by
      have : (16 : Nat) ^ 6 ≤ 32 * 9 ^ 6 := by decide
      have h3 : 9 ^ 6 * Y ≤ 9 ^ 6 * (32 * X) := by
        calc 9 ^ 6 * Y ≤ 16 ^ 6 * X := h1
          _ ≤ (32 * 9 ^ 6) * X := Nat.mul_le_mul_right _ this
          _ = 9 ^ 6 * (32 * X) := by rw [Nat.mul_comm 32, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    have : (2 : Nat) ^ 5 = 32 := rfl
    omega

theorem master5 (L : Nat) (hL : 102 ≤ L) : 1944 * L ^ 5 < 2 ^ (L - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = 102 + q := ⟨L - 102, by omega⟩
  clear hL
  induction q with
  | zero => decide
  | succ q ih =>
    have e2 : 102 + (q + 1) - 1 = (102 + q - 1) + 1 := by omega
    rw [e2, show 2 ^ ((102 + q - 1) + 1) = 2 ^ (102 + q - 1) * 2 from Nat.pow_succ _ _]
    have h8 : 8 * (102 + (q + 1)) ≤ 9 * (102 + q) := by omega
    have h1 : 8 ^ 5 * (102 + (q + 1)) ^ 5 ≤ 9 ^ 5 * (102 + q) ^ 5 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h8 5
    generalize (102 + q) ^ 5 = X at ih h1
    generalize (102 + (q + 1)) ^ 5 = Y at h1 ⊢
    have h2 : Y ≤ 2 * X := by
      have h3 : 8 ^ 5 * Y ≤ 8 ^ 5 * (2 * X) := by
        calc 8 ^ 5 * Y ≤ 9 ^ 5 * X := h1
          _ ≤ (2 * 8 ^ 5) * X := Nat.mul_le_mul_right _ (by decide)
          _ = 8 ^ 5 * (2 * X) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    omega

theorem master6 (L : Nat) (hL : 102 ≤ L) : 3888 * (6 * L + 1) ^ 5 + 4 ≤ 2 ^ (L - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = 102 + q := ⟨L - 102, by omega⟩
  clear hL
  induction q with
  | zero => decide
  | succ q ih =>
    have e2 : 102 + (q + 1) - 1 = (102 + q - 1) + 1 := by omega
    rw [e2, show 2 ^ ((102 + q - 1) + 1) = 2 ^ (102 + q - 1) * 2 from Nat.pow_succ _ _]
    have h8 : 8 * (6 * (102 + (q + 1)) + 1) ≤ 9 * (6 * (102 + q) + 1) := by omega
    have h1 : 8 ^ 5 * (6 * (102 + (q + 1)) + 1) ^ 5 ≤ 9 ^ 5 * (6 * (102 + q) + 1) ^ 5 := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h8 5
    generalize (6 * (102 + q) + 1) ^ 5 = X at ih h1
    generalize (6 * (102 + (q + 1)) + 1) ^ 5 = Y at h1 ⊢
    have h2 : Y ≤ 2 * X := by
      have h3 : 8 ^ 5 * Y ≤ 8 ^ 5 * (2 * X) := by
        calc 8 ^ 5 * Y ≤ 9 ^ 5 * X := h1
          _ ≤ (2 * 8 ^ 5) * X := Nat.mul_le_mul_right _ (by decide)
          _ = 8 ^ 5 * (2 * X) := by rw [Nat.mul_comm 2, Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    omega

theorem master7 (K : Nat) : (3888 * K ^ 5 + 4) * 2 ^ K < 2 ^ 40 * 3 ^ K := by
  rcases Nat.lt_or_ge K 14 with hK | hK
  · have : ∀ K, K < 14 → (3888 * K ^ 5 + 4) * 2 ^ K < 2 ^ 40 * 3 ^ K := by decide
    exact this K hK
  · obtain ⟨q, rfl⟩ : ∃ q, K = 14 + q := ⟨K - 14, by omega⟩
    clear hK
    induction q with
    | zero => decide
    | succ q ih =>
      have e : 14 + (q + 1) = (14 + q) + 1 := by omega
      rw [e, show 2 ^ (14 + q + 1) = 2 ^ (14 + q) * 2 from Nat.pow_succ _ _,
        show 3 ^ (14 + q + 1) = 3 ^ (14 + q) * 3 from Nat.pow_succ _ _]
      have h8 : 13 * (14 + q + 1) ≤ 14 * (14 + q) := by omega
      have h1 : 13 ^ 5 * (14 + q + 1) ^ 5 ≤ 14 ^ 5 * (14 + q) ^ 5 := by
        rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h8 5
      generalize (14 + q) ^ 5 = X at ih h1
      generalize (14 + q + 1) ^ 5 = Y at h1 ⊢
      have h2 : 2 * Y ≤ 3 * X := by
        have h3 : 13 ^ 5 * (2 * Y) ≤ 13 ^ 5 * (3 * X) := by
          calc 13 ^ 5 * (2 * Y) = 2 * (13 ^ 5 * Y) := by rw [Nat.mul_left_comm]
            _ ≤ 2 * (14 ^ 5 * X) := Nat.mul_le_mul_left _ h1
            _ = (2 * 14 ^ 5) * X := by rw [Nat.mul_assoc]
            _ ≤ (3 * 13 ^ 5) * X := Nat.mul_le_mul_right _ (by decide)
            _ = 13 ^ 5 * (3 * X) := by rw [Nat.mul_comm 3, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      generalize 2 ^ (14 + q) = T2 at ih ⊢
      generalize 3 ^ (14 + q) = T3 at ih ⊢
      have h4 : (3888 * Y + 4) * 2 ≤ (3888 * X + 4) * 3 := by omega
      calc (3888 * Y + 4) * (T2 * 2) = ((3888 * Y + 4) * 2) * T2 := by
            rw [Nat.mul_comm T2, ← Nat.mul_assoc]
        _ ≤ ((3888 * X + 4) * 3) * T2 := Nat.mul_le_mul_right _ h4
        _ = ((3888 * X + 4) * T2) * 3 := by rw [Nat.mul_assoc, Nat.mul_comm 3, ← Nat.mul_assoc]
        _ < (2 ^ 40 * T3) * 3 := Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ = 2 ^ 40 * (T3 * 3) := by rw [Nat.mul_assoc]

/-- `24^5·(2^M + 2)^8 ≤ 2^(8M + 26)` for `M ≥ 3` -/
theorem pow8_top (M : Nat) (hM : 3 ≤ M) : 24 ^ 5 * (2 ^ M + 2) ^ 8 ≤ 2 ^ (8 * M + 26) := by
  have h8 : 8 ≤ 2 ^ M := by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hM
  have h1 : 4 * (2 ^ M + 2) ≤ 5 * 2 ^ M := by omega
  have h2 : 4 ^ 8 * (2 ^ M + 2) ^ 8 ≤ 5 ^ 8 * (2 ^ M) ^ 8 := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 8
  have e : 2 ^ (8 * M + 26) = (2 ^ M) ^ 8 * 2 ^ 26 := by rw [Nat.pow_add, Nat.mul_comm 8 M, Nat.pow_mul]
  rw [e]
  generalize (2 ^ M) ^ 8 = P at h2 ⊢
  generalize (2 ^ M + 2) ^ 8 = Q at h2 ⊢
  have h3 : 4 ^ 8 * (24 ^ 5 * Q) ≤ 4 ^ 8 * (P * 2 ^ 26) := by
    calc 4 ^ 8 * (24 ^ 5 * Q) = 24 ^ 5 * (4 ^ 8 * Q) := by rw [Nat.mul_left_comm]
      _ ≤ 24 ^ 5 * (5 ^ 8 * P) := Nat.mul_le_mul_left _ h2
      _ = (24 ^ 5 * 5 ^ 8) * P := by rw [Nat.mul_assoc]
      _ ≤ (4 ^ 8 * 2 ^ 26) * P := Nat.mul_le_mul_right _ (by decide)
      _ = 4 ^ 8 * (P * 2 ^ 26) := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 26)]
  exact Nat.le_of_mul_le_mul_left h3 (by decide)

/-- `3·(285 + 5B) ≤ 2^(B-1)` for `B ≥ 20` -/
theorem master_len (B : Nat) (hB : 20 ≤ B) : 3 * (285 + 5 * B) ≤ 2 ^ (B - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, B = 20 + q := ⟨B - 20, by omega⟩
  clear hB
  induction q with
  | zero => decide
  | succ q ih =>
    have e2 : 20 + (q + 1) - 1 = (20 + q - 1) + 1 := by omega
    rw [e2, show 2 ^ ((20 + q - 1) + 1) = 2 ^ (20 + q - 1) * 2 from Nat.pow_succ _ _]
    omega

/-! ## candidates -/

theorem cand_true (d w : Nat) (h : cand d w = true) :
    1 ≤ d ∧ (2 ^ nexp d - 3 ^ d) * w ≤ 4 * 2 ^ nexp d := by
  simp only [cand, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

theorem nexp_le2 (d : Nat) (hd : 1 ≤ d) : nexp d ≤ 2 * d := by
  have h := nexp_lt2 d hd
  have h4 : 3 ^ d ≤ 2 ^ (2 * d) := by
    rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) d
  have : 2 ^ nexp d < 2 ^ (2 * d + 1) := by rw [Nat.pow_succ]; omega
  have := lt_of_pow2_lt _ _ this
  omega

/-- a candidate at level `d` lies below `1944·d^5` -/
theorem cand_bound (h512 : T512Int) (d w : Nat) (hc : cand d w = true) : w ≤ 1944 * d ^ 5 := by
  obtain ⟨hd, hc⟩ := cand_true d w hc
  have hN := nexp_le2 d hd
  have h1 := nexp_lt d
  have h2 := nexp_le d
  have hN1 : 1 ≤ nexp d := by unfold nexp; omega
  have hT := (h512 d (nexp d) hN1).1 h1
  have hdN : (d + nexp d) ^ 5 ≤ (3 * d) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e : (3 * d) ^ 5 = 243 * d ^ 5 := by rw [Nat.mul_pow]
  rw [e] at hdN
  generalize (d + nexp d) ^ 5 = K at hT hdN
  generalize 2 ^ nexp d = P at h1 h2 hT hc
  generalize 3 ^ d = Q at h1 h2 hT hc
  have hQ : 0 < Q := by omega
  -- Q·w ≤ K·(P-Q)·w ≤ K·4P ≤ 8·K·Q
  have h3 : Q * w ≤ K * (4 * P) := by
    calc Q * w ≤ (K * (P - Q)) * w := Nat.mul_le_mul_right _ hT
      _ = K * ((P - Q) * w) := by rw [Nat.mul_assoc]
      _ ≤ K * (4 * P) := Nat.mul_le_mul_left _ hc
  have h4 : K * (4 * P) ≤ Q * (8 * K) := by
    calc K * (4 * P) ≤ K * (4 * (2 * Q)) := Nat.mul_le_mul_left _ (by omega)
      _ = Q * (8 * K) := by rw [← Nat.mul_assoc, Nat.mul_comm K, Nat.mul_comm Q]; ac_rfl
  have h5 : w ≤ 8 * K := Nat.le_of_mul_le_mul_left (Nat.le_trans h3 h4) hQ
  omega

/-- two candidates at levels `d2 < d1`: the smaller one lies below `3888 (d1-d2)^5 + 4` -/
theorem cand_sep (h512 : T512Int) (w1 d1 w2 d2 : Nat) (c1 : cand d1 w1 = true) (c2 : cand d2 w2 = true)
    (hd : d2 < d1) : w1 < 3888 * (d1 - d2) ^ 5 + 4 ∨ w2 < 3888 * (d1 - d2) ^ 5 + 4 := by
  obtain ⟨hd1, k1⟩ := cand_true d1 w1 c1
  obtain ⟨hd2, k2⟩ := cand_true d2 w2 c2
  have hf := nexp_diff d1 d2 (by omega) hd1
  have hW1 : (2 ^ nexp d1 - 3 ^ d1) * (min w1 w2 / 4) ≤ 2 ^ nexp d1 := by
    have : 4 * ((2 ^ nexp d1 - 3 ^ d1) * (min w1 w2 / 4)) ≤ 4 * 2 ^ nexp d1 := by
      calc 4 * ((2 ^ nexp d1 - 3 ^ d1) * (min w1 w2 / 4)) = (2 ^ nexp d1 - 3 ^ d1) * (4 * (min w1 w2 / 4)) := by
            rw [Nat.mul_left_comm]
        _ ≤ (2 ^ nexp d1 - 3 ^ d1) * w1 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 * 2 ^ nexp d1 := k1
    omega
  have hW2 : (2 ^ nexp d2 - 3 ^ d2) * (min w1 w2 / 4) ≤ 2 ^ nexp d2 := by
    have : 4 * ((2 ^ nexp d2 - 3 ^ d2) * (min w1 w2 / 4)) ≤ 4 * 2 ^ nexp d2 := by
      calc 4 * ((2 ^ nexp d2 - 3 ^ d2) * (min w1 w2 / 4)) = (2 ^ nexp d2 - 3 ^ d2) * (4 * (min w1 w2 / 4)) := by
            rw [Nat.mul_left_comm]
        _ ≤ (2 ^ nexp d2 - 3 ^ d2) * w2 := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 * 2 ^ nexp d2 := k2
    omega
  have hs := gen_sep h512 d1 d2 (nexp d1) (nexp d2) (min w1 w2 / 4) hd (nexp_lt d1) (nexp_lt2 d1 hd1)
    (nexp_lt d2) (nexp_lt2 d2 hd2) hW1 hW2
  have h5 : (d1 - d2 + (nexp d1 - nexp d2)) ^ 5 ≤ (3 * (d1 - d2)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have e : (3 * (d1 - d2)) ^ 5 = 243 * (d1 - d2) ^ 5 := by rw [Nat.mul_pow]
  rw [e] at h5
  have : min w1 w2 < 3888 * (d1 - d2) ^ 5 + 4 := by omega
  rcases Nat.le_total w1 w2 with h | h
  · left; rw [Nat.min_eq_left h] at this; exact this
  · right; rw [Nat.min_eq_right h] at this; exact this

end Q281L
