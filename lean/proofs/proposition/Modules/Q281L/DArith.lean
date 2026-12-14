import Q281L.Sep

/-!
# Q281 round 5: arithmetic for the detour construction

* `nexp d`: the exponent `N` with `3^d < 2^N < 2·3^d`; `cand d w`: the candidate test `Δ_d·w ≤ 4·2^N`;
  `bdet w`: the detour length `⌊(3·bitlen(w) + 38)/8⌋`.
* `Safe w σ`: no down-run from the end of the walk `σ` (from `w`) comes back to `w`.
* `collide`: Lemma C for a walk, with the exponent identified as `nexp`.
* `safe_i`, `safe_ii`, `safe_R`: the two safe classes, and class (i) for non-candidates with relative carry ≤ 2.
* carry bounds: `carry_downRun_le`, `valuation_floor`, `iterU_upper`; `detour_top_le`.
-/

namespace Q281L

open Q281Gaps

def nexp (d : Nat) : Nat := Nat.log2 (3 ^ d) + 1

theorem nexp_lt (d : Nat) : 3 ^ d < 2 ^ nexp d := Nat.lt_log2_self

theorem nexp_le (d : Nat) : 2 ^ nexp d ≤ 2 * 3 ^ d := by
  have h := Nat.log2_self_le (n := 3 ^ d) (by have := Nat.pow_pos (n := d) (by decide : 0 < 3); omega)
  unfold nexp; rw [Nat.pow_succ]; omega

theorem nexp_lt2 (d : Nat) (hd : 1 ≤ d) : 2 ^ nexp d < 2 * 3 ^ d := by
  have h := nexp_le d
  have h1 : 1 ≤ nexp d := by unfold nexp; omega
  have hne : 2 ^ nexp d ≠ 2 * 3 ^ d := by
    intro e
    obtain ⟨M, hM⟩ : ∃ M, nexp d = M + 1 := ⟨nexp d - 1, by omega⟩
    rw [hM, Nat.pow_succ] at e
    exact three_pow_ne_two_pow d M hd (by omega)
  omega

theorem pow2_unique (A N M : Nat) (h1 : A < 2 ^ N) (h2 : 2 ^ N ≤ 2 * A) (h3 : A < 2 ^ M) (h4 : 2 ^ M ≤ 2 * A) :
    N = M := by
  rcases Nat.lt_trichotomy N M with h | h | h
  · have : 2 ^ (N + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) h
    rw [Nat.pow_succ] at this; omega
  · exact h
  · have : 2 ^ (M + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) h
    rw [Nat.pow_succ] at this; omega

theorem nexp_unique (d N : Nat) (h1 : 3 ^ d < 2 ^ N) (h2 : 2 ^ N ≤ 2 * 3 ^ d) : N = nexp d :=
  pow2_unique _ _ _ h1 h2 (nexp_lt d) (nexp_le d)

/-- the candidate test: `(2^N - 3^d)·w ≤ 4·2^N` with `N = nexp d`, and `d ≥ 1` -/
def cand (d w : Nat) : Bool := decide (1 ≤ d) && decide ((2 ^ nexp d - 3 ^ d) * w ≤ 4 * 2 ^ nexp d)

/-- the detour length for a candidate `w` -/
def bdet (w : Nat) : Nat := (3 * (Nat.log2 w + 1) + 38) / 8

/-- no down-run from the end of `σ` returns to its start `w` -/
def Safe (w : Nat) (σ : List Bool) : Prop := ∀ τ, drun τ (walk σ w) ≠ w

theorem collide (w : Nat) (σ : List Bool) (τ : Nat) (hw : 3 ≤ w) (hd : 1 ≤ ups σ)
    (hC : carry w σ ≤ (w - 2) * 3 ^ ups σ) (he : drun τ (walk σ w) = w) :
    (w - 1) * (2 ^ nexp (ups σ) - 3 ^ ups σ) < 3 ^ ups σ + carry w σ ∧
      carry w σ ≤ w * (2 ^ nexp (ups σ) - 3 ^ ups σ) := by
  obtain ⟨h1, h2⟩ := (drun_eq_iff τ _ w (by omega)).1 he
  have hid := carry_id σ w
  have hp : 2 ^ (τ + σ.length) = 2 ^ σ.length * 2 ^ τ := by rw [Nat.pow_add, Nat.mul_comm]
  have hq : 0 < 2 ^ σ.length := Nat.pow_pos (by decide)
  have g1 : (w - 1) * 2 ^ (τ + σ.length) < 3 ^ ups σ * w + carry w σ := by
    rw [← hid, hp]
    have := Nat.mul_lt_mul_of_pos_left h1 hq
    calc (w - 1) * (2 ^ σ.length * 2 ^ τ) = 2 ^ σ.length * ((w - 1) * 2 ^ τ) := by ac_rfl
      _ < _ := this
  have g2 : 3 ^ ups σ * w + carry w σ ≤ w * 2 ^ (τ + σ.length) := by
    rw [← hid, hp]
    calc 2 ^ σ.length * walk σ w ≤ 2 ^ σ.length * (w * 2 ^ τ) := Nat.mul_le_mul_left _ h2
      _ = w * (2 ^ σ.length * 2 ^ τ) := by ac_rfl
  obtain ⟨a1, a2, a3, a4⟩ := lemmaC w (ups σ) (carry w σ) (τ + σ.length) hw hd hC g1 g2
  have hN := nexp_unique (ups σ) (τ + σ.length) a1 (Nat.le_of_lt a2)
  rw [← hN]; exact ⟨a3, a4⟩

/-- class (i) -/
theorem safe_i (w : Nat) (σ : List Bool) (hw : 3 ≤ w) (hd : 1 ≤ ups σ)
    (hC : carry w σ ≤ (w - 2) * 3 ^ ups σ)
    (h : 3 ^ ups σ + carry w σ ≤ (w - 1) * (2 ^ nexp (ups σ) - 3 ^ ups σ)) : Safe w σ := by
  intro τ he
  have := (collide w σ τ hw hd hC he).1
  omega

/-- class (ii) -/
theorem safe_ii (w : Nat) (σ : List Bool) (hw : 3 ≤ w) (hd : 1 ≤ ups σ)
    (hC : carry w σ ≤ (w - 2) * 3 ^ ups σ)
    (h : w * (2 ^ nexp (ups σ) - 3 ^ ups σ) < carry w σ) : Safe w σ := by
  intro τ he
  have := (collide w σ τ hw hd hC he).2
  omega

/-- class (i) for a non-candidate whose carry is at most `2·3^d` -/
theorem safe_R (w : Nat) (σ : List Bool) (hw : 4 ≤ w) (hd : 1 ≤ ups σ)
    (hnc : cand (ups σ) w = false) (hC : carry w σ ≤ 2 * 3 ^ ups σ) : Safe w σ := by
  have hlt := nexp_lt (ups σ)
  have hle := nexp_le (ups σ)
  simp only [cand, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnc
  generalize hN : 2 ^ nexp (ups σ) = P at *
  generalize hQ : 3 ^ ups σ = Q at *
  have hnc' : 4 * P < (P - Q) * w := by
    rcases hnc with h | h
    · omega
    · omega
  apply safe_i w σ (by omega) hd
  · rw [hQ]
    calc carry w σ ≤ 2 * Q := hC
      _ ≤ (w - 2) * Q := Nat.mul_le_mul_right _ (by omega)
  · rw [hN, hQ]
    have e : (w - 1) * (P - Q) + (P - Q) = (P - Q) * w := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega

theorem ups_replicate_false (k : Nat) : ups (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ups, ih]

/-- a down-run before `σ` multiplies the carry by at most `2^j` and adds less than `2^j·3^(ups σ)` -/
theorem carry_downRun_le (j z : Nat) (σ : List Bool) :
    carry z (List.replicate j false ++ σ) + 3 ^ ups σ ≤ 2 ^ j * (carry (drun j z) σ + 3 ^ ups σ) := by
  induction j generalizing z with
  | zero => simp [drun, walk]
  | succ k ih =>
    show (z % 2) * 3 ^ ups (List.replicate k false ++ σ) + 2 * carry (D z) (List.replicate k false ++ σ)
        + 3 ^ ups σ ≤ 2 ^ (k + 1) * (carry (drun (k + 1) z) σ + 3 ^ ups σ)
    have hu : ups (List.replicate k false ++ σ) = ups σ := by
      rw [ups_append, ups_replicate_false]; omega
    rw [hu, drun_succ, Nat.pow_succ]
    have h := ih (D z)
    have hz : z % 2 ≤ 1 := by omega
    have : (z % 2) * 3 ^ ups σ ≤ 3 ^ ups σ := by
      calc (z % 2) * 3 ^ ups σ ≤ 1 * 3 ^ ups σ := Nat.mul_le_mul_right _ hz
        _ = 3 ^ ups σ := Nat.one_mul _
    generalize carry (D z) (List.replicate k false ++ σ) = A at *
    generalize carry (drun k (D z)) σ = B at *
    generalize 3 ^ ups σ = Q at *
    generalize 2 ^ k = P at *
    have e : 2 * (P * (B + Q)) = P * 2 * (B + Q) := by ac_rfl
    omega

/-- valuation floor: if `p = 2^ν·q` with `q` odd and the walk starts with at least `ν+1` up-steps, then
`carry p ≥ 2^ν·3^(d-ν-1)` -/
theorem valuation_floor (ν q r : Nat) (σ : List Bool) (hq : q % 2 = 1) (hr : ν + 1 ≤ r) :
    2 ^ ν * 3 ^ (r + ups σ - ν - 1) ≤ carry (2 ^ ν * q) (List.replicate r true ++ σ) := by
  induction ν generalizing q r with
  | zero =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    show 1 * 3 ^ (r' + 1 + ups σ - 0 - 1) ≤
      ((1 * q) % 2) * 3 ^ ups (List.replicate r' true ++ σ) + 2 * carry (U (1 * q)) (List.replicate r' true ++ σ)
    rw [ups_append, ups_replicate_true, Nat.one_mul, Nat.one_mul, hq, Nat.one_mul]
    have : r' + 1 + ups σ - 0 - 1 = r' + ups σ := by omega
    rw [this]; omega
  | succ n ih =>
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have h3q : (3 * q) % 2 = 1 := by omega
    have hU : U (2 ^ (n + 1) * q) = 2 ^ n * (3 * q) := by
      unfold U; rw [Nat.pow_succ]
      have : 2 ^ n * 2 * q * 3 = 2 * (2 ^ n * (3 * q)) := by ac_rfl
      rw [show 3 * (2 ^ n * 2 * q) = 2 ^ n * 2 * q * 3 by ac_rfl, this]; omega
    have hev : (2 ^ (n + 1) * q) % 2 = 0 := by
      rw [Nat.pow_succ, show 2 ^ n * 2 * q = 2 * (2 ^ n * q) by ac_rfl]; omega
    show 2 ^ (n + 1) * 3 ^ (r' + 1 + ups σ - (n + 1) - 1) ≤
      ((2 ^ (n + 1) * q) % 2) * 3 ^ ups (List.replicate r' true ++ σ)
        + 2 * carry (U (2 ^ (n + 1) * q)) (List.replicate r' true ++ σ)
    rw [hev, Nat.zero_mul, Nat.zero_add, hU]
    have h := ih (3 * q) r' h3q (by omega)
    have : r' + 1 + ups σ - (n + 1) - 1 = r' + ups σ - n - 1 := by omega
    rw [this, Nat.pow_succ]
    calc 2 ^ n * 2 * 3 ^ (r' + ups σ - n - 1) = 2 * (2 ^ n * 3 ^ (r' + ups σ - n - 1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 h

/-- upper bound on a pure up-run: `2^k·U^k(x) < 3^k·(x+1)` -/
theorem iterU_upper (k x : Nat) : 2 ^ k * iterU k x + 2 ^ k ≤ 3 ^ k * (x + 1) := by
  have hc := carry_upRun k x
  have hid := carry_id (List.replicate k true) x
  rw [List.length_replicate, ups_replicate_true, walk_replicate_true] at hid
  rw [hid, Nat.mul_add, Nat.mul_one]; omega

/-- lower bound on a pure up-run: `3^k·x ≤ 2^k·U^k(x)` -/
theorem iterU_lower (k x : Nat) : 3 ^ k * x ≤ 2 ^ k * iterU k x := by
  have hid := carry_id (List.replicate k true) x
  rw [List.length_replicate, ups_replicate_true, walk_replicate_true] at hid
  omega

/-- the detour top: `2^b·U(D^b v) ≤ U v + 2^(b+1)` -/
theorem detour_top_le (b v : Nat) : 2 ^ b * U (drun b v) ≤ U v + 2 ^ (b + 1) := by
  rw [iterD_ceil]
  have hp : 0 < 2 ^ b := Nat.pow_pos (by decide)
  generalize hP : 2 ^ b = P at *
  have hq := Nat.div_mul_le_self (v + P - 1) P
  have hq2 : (v + P - 1) / P * P ≤ v + P - 1 := hq
  generalize hz : (v + P - 1) / P = z at *
  rw [Nat.pow_succ, hP]
  unfold U
  have h1 : P * ((3 * z + 1) / 2) ≤ (3 * (z * P) + P) / 2 := by
    have : P * ((3 * z + 1) / 2) * 2 ≤ P * (3 * z + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have e : P * (3 * z + 1) = 3 * (z * P) + P := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    omega
  omega

end Q281L
