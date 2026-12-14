import Q281L.CertData
import Q281L.Plain

/-!
# Q281 round 5: every length `726 ≤ l` with `64·l^5 < 2^101` (so `l ≤ 524287`) is a cycle length

The plain construction of `Q281L.Plain` on the kernel-checked chain of `Q281L.CertData`, with two side conditions
per piece (`sideOK 726`, checked by the kernel) that make `A ≥ 1` and `s ≥ 1` for every `l ≥ 726`.
Takes `T512Int` as a hypothesis.
-/

namespace Q281L

open Q281Gaps

theorem exists_log3 (N : Nat) (hN : 1 ≤ N) : ∃ a, 3 ^ a ≤ N ∧ N < 3 ^ (a + 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; exact ⟨0, by decide, by decide⟩
    · obtain ⟨a, h1, h2⟩ := ih h0
      by_cases h : k + 1 < 3 ^ (a + 1)
      · exact ⟨a, by omega, h⟩
      · refine ⟨a + 1, by omega, ?_⟩
        have : k + 1 = 3 ^ (a + 1) := by omega
        rw [this, Nat.pow_succ 3 (a + 1)]
        have : 0 < 3 ^ (a + 1) := Nat.pow_pos (by decide)
        omega

/-- the side conditions of a piece for all lengths `≥ L` -/
def sideOK (L : Nat) (pc : Piece) : Bool :=
  let aP := ups (pword pc.t.m pc.t.w)
  3 ^ (pc.j + aP + pc.t.rho + 1) ≤ 2 ^ L && 2 ^ L * 3 ^ (pc.t.m - (pc.j + aP)) < 3 ^ L

theorem side_ok : chain.all (sideOK 726) = true := by decide +kernel

theorem chain_length : chain.length = 194 := by decide +kernel

theorem all_chunk {α : Type} (L : List α) (p : α → Bool) (a n : Nat) (h1 : ((L.drop a).take n).all p = true)
    (h2 : (L.drop (a + n)).all p = true) : (L.drop a).all p = true := by
  rw [← List.take_append_drop n (L.drop a), List.all_append, h1, List.drop_drop]
  simpa using h2

theorem chain_all_ok : chain.all pieceOK = true := by
  have h4 : (chain.drop (147 + 47)).all pieceOK = true := by
    rw [List.drop_eq_nil_of_le (by rw [chain_length]; decide)]; rfl
  have h3 := all_chunk chain pieceOK 147 47 pieces_ok_3 h4
  have h2 := all_chunk chain pieceOK 98 49 pieces_ok_2 h3
  have h1 := all_chunk chain pieceOK 49 49 pieces_ok_1 h2
  have h0 := all_chunk chain pieceOK 0 49 pieces_ok_0 h1
  simpa using h0

theorem grow_ratio (L e : Nat) (h : 2 ^ L * 3 ^ e < 3 ^ L) (l : Nat) (hl : L ≤ l) : 2 ^ l * 3 ^ e < 3 ^ l := by
  induction l with
  | zero => have : L = 0 := by omega
            subst this; exact h
  | succ k ih =>
    rcases Nat.lt_or_ge k L with hk | hk
    · have : L = k + 1 := by omega
      subst this; exact h
    · have ih' := ih hk
      rw [Nat.pow_succ, Nat.pow_succ]
      calc 2 ^ k * 2 * 3 ^ e = 2 * (2 ^ k * 3 ^ e) := by ac_rfl
        _ < 2 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih' (by decide)
        _ ≤ 3 ^ k * 3 := by omega

theorem pow3_lt_iff (a b : Nat) (h : 3 ^ a < 3 ^ b) : a < b := by
  rcases Nat.lt_or_ge a b with h' | h'
  · exact h'
  · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h'; omega

/-- every `l` with `726 ≤ l` and `64·l^5 < 2^101` is the length of a simple cycle -/
theorem cycle_mid (h512 : T512Int) (l : Nat) (hl : 726 ≤ l) (hbig : 64 * l ^ 5 < 2 ^ 101) :
    ∃ c, IsCycle c l := by
  obtain ⟨a0, ha1, ha2⟩ := exists_log3 (2 ^ l) (Nat.one_le_two_pow)
  obtain ⟨pc, hmem, hR1, hR2⟩ := chain_cover chain chain_ok l a0 ha1 ha2
  have hpc := List.all_eq_true.1 chain_all_ok pc hmem
  have hside := List.all_eq_true.1 side_ok pc hmem
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨hs1, hs2⟩ := hside
  obtain ⟨aP, hAP⟩ : ∃ aP, ups (pword pc.t.m pc.t.w) = aP := ⟨_, rfl⟩
  rw [hAP] at hs1 hs2
  have h2L : 2 ^ 726 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
  apply plain_cycle h512 pc hpc l a0 hR1 hR2 _ _ hbig
  · -- A ≥ 1
    rw [hAP]
    rcases Nat.lt_or_ge a0 (pc.j + aP + pc.t.rho + 1) with h | h
    · exfalso
      have : 3 ^ (a0 + 1) ≤ 3 ^ (pc.j + aP + pc.t.rho + 1) := Nat.pow_le_pow_right (by decide) h
      omega
    · exact h
  · -- s ≥ 1
    rw [hAP]
    have hg := grow_ratio 726 _ hs2 l hl
    have : 3 ^ (a0 + (pc.t.m - (pc.j + aP))) < 3 ^ l := by
      rw [Nat.pow_add]
      calc 3 ^ a0 * 3 ^ (pc.t.m - (pc.j + aP)) ≤ 2 ^ l * 3 ^ (pc.t.m - (pc.j + aP)) := Nat.mul_le_mul_right _ ha1
        _ < 3 ^ l := hg
    have := pow3_lt_iff _ _ this
    omega

end Q281L
