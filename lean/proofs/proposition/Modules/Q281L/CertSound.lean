import Q281L.CertDefs
import Q281L.CertData

/-!
# Soundness of the certificate's Boolean checks (generic part)

* `nodupM_sound`, `maskOf_testBit`: the bit-mask tests.
* `depthOf_eq`: the depth of `v` above `y` is `depthOf y v` whenever it exists.
* `winOK_sound`: what `winOK` guarantees at that depth.
* `chainFrom_sound`: the chain covers every `R = N/Dn` in `[1, 3)`.
-/

namespace Q281L

open Q281Gaps

theorem bit_iff (a v : Nat) : (a >>> v) % 2 = 1 ↔ a.testBit v = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp

theorem maskOf_testBit (vs : List Nat) (v : Nat) (h : v ∈ vs) : (maskOf vs).testBit v = true := by
  induction vs with
  | nil => simp at h
  | cons a as ih =>
    simp only [maskOf, Nat.testBit_or, Nat.one_shiftLeft, Bool.or_eq_true]
    rcases List.mem_cons.1 h with h | h
    · subst h; right; exact Nat.testBit_two_pow_self
    · left; exact ih h

theorem not_mem_of_mask (vs : List Nat) (v : Nat) (h : Nat.beq ((maskOf vs >>> v) % 2) 0 = true) : v ∉ vs := by
  intro hv
  have h1 := (bit_iff _ _).2 (maskOf_testBit vs v hv)
  have h2 : (maskOf vs >>> v) % 2 = 0 := Nat.eq_of_beq_eq_true h
  omega

theorem nodupM_sound (vs : List Nat) (acc : Nat) (h : nodupM vs acc = true) :
    vs.Nodup ∧ ∀ v ∈ vs, acc.testBit v = false := by
  induction vs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [nodupM, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ih1, ih2⟩ := ih _ h2
    have ha : acc.testBit a = false := by
      have : (acc >>> a) % 2 = 0 := Nat.eq_of_beq_eq_true h1
      cases hb : acc.testBit a
      · rfl
      · have := (bit_iff acc a).2 hb; omega
    refine ⟨List.nodup_cons.2 ⟨?_, ih1⟩, ?_⟩
    · intro hm
      have := ih2 a hm
      simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at this
    · intro v hv
      rcases List.mem_cons.1 hv with hv | hv
      · subst hv; exact ha
      · have := ih2 v hv
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem depthOf_eq (y v k : Nat) (hy : 2 ≤ y) (h1 : (y - 1) * 2 ^ k < v) (h2 : v ≤ y * 2 ^ k) :
    depthOf y v = k := by
  unfold depthOf
  have hy1 : 0 < y - 1 := by omega
  -- 2^k ≤ (v-1)/(y-1) < 2^(k+1)
  have hq1 : 2 ^ k ≤ (v - 1) / (y - 1) := by
    rw [Nat.le_div_iff_mul_le hy1]; rw [Nat.mul_comm]; omega
  have hq2 : (v - 1) / (y - 1) < 2 ^ (k + 1) := by
    rw [Nat.div_lt_iff_lt_mul hy1]
    have : y * 2 ^ k ≤ (y - 1) * 2 ^ k + (y - 1) * 2 ^ k := by
      have e : y * 2 ^ k = (y - 1) * 2 ^ k + 2 ^ k := by
        rw [← Nat.succ_mul]; congr 1; omega
      have : 2 ^ k ≤ (y - 1) * 2 ^ k := Nat.le_mul_of_pos_left _ hy1
      omega
    rw [Nat.pow_succ]
    have e2 : 2 ^ k * 2 * (y - 1) = (y - 1) * 2 ^ k + (y - 1) * 2 ^ k := by
      rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.two_mul, Nat.mul_comm (2 ^ k) (y - 1)]
    omega
  have hne : (v - 1) / (y - 1) ≠ 0 := by
    have : 0 < 2 ^ k := Nat.pow_pos (by decide); omega
  apply Nat.le_antisymm
  · have := (Nat.log2_lt hne).2 hq2; omega
  · exact (Nat.le_log2 hne).2 hq1

theorem winOK_sound (y al be v k : Nat) (hy : 2 ≤ y) (h : winOK y al be v = true)
    (h1 : (y - 1) * 2 ^ k < v) (h2 : v ≤ y * 2 ^ k) :
    k ≤ GRID ∧ (v * 2 ^ (GRID - k) ≤ al ∨ be ≤ (v - 1) * 2 ^ (GRID - k)) := by
  have hk := depthOf_eq y v k hy h1 h2
  unfold winOK at h
  simp only [hk] at h
  have hc : ((y - 1) * 2 ^ k < v && v ≤ y * 2 ^ k) = true := by simp [h1, h2]
  rw [if_pos hc] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

theorem chainFrom_sound (cs : List Piece) (c : Nat) (h : chainFrom c cs = true) (N Dn : Nat)
    (h1 : c * Dn ≤ 2 ^ PREC * N) (h2 : 2 ^ PREC * N < 3 * 2 ^ PREC * Dn) :
    ∃ pc ∈ cs, pc.lo * Dn ≤ 2 ^ PREC * N ∧ 2 ^ PREC * N < pc.hi * Dn := by
  induction cs generalizing c with
  | nil =>
    simp only [chainFrom, decide_eq_true_eq] at h
    have := Nat.mul_le_mul_right Dn h
    omega
  | cons pc rest ih =>
    simp only [chainFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlo, hrest⟩ := h
    by_cases hR : 2 ^ PREC * N < pc.hi * Dn
    · exact ⟨pc, List.mem_cons_self .., Nat.le_trans (Nat.mul_le_mul_right Dn hlo) h1, hR⟩
    · have h1' : max c pc.hi * Dn ≤ 2 ^ PREC * N := by
        rcases Nat.le_total c pc.hi with hc | hc
        · rw [Nat.max_eq_right hc]; omega
        · rw [Nat.max_eq_left hc]; exact h1
      obtain ⟨q, hq, hq1, hq2⟩ := ih (max c pc.hi) hrest h1'
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩

/-- the cover: every `R_l = 2^l / 3^a0` with `3^a0 ≤ 2^l < 3^(a0+1)` lies in a piece of a checked chain -/
theorem chain_cover (cs : List Piece) (h : chainOK cs = true) (l a0 : Nat) (ha : 3 ^ a0 ≤ 2 ^ l)
    (hb : 2 ^ l < 3 ^ (a0 + 1)) :
    ∃ pc ∈ cs, pc.lo * 3 ^ a0 ≤ 2 ^ PREC * 2 ^ l ∧ 2 ^ PREC * 2 ^ l < pc.hi * 3 ^ a0 := by
  apply chainFrom_sound cs (2 ^ PREC) h
  · exact Nat.mul_le_mul_left _ ha
  · rw [Nat.pow_succ] at hb
    have hp : 0 < 2 ^ PREC := Nat.pow_pos (by decide)
    have := Nat.mul_lt_mul_of_pos_left hb hp
    calc 2 ^ PREC * 2 ^ l < 2 ^ PREC * (3 ^ a0 * 3) := this
      _ = 3 * 2 ^ PREC * 3 ^ a0 := by rw [Nat.mul_comm 3 (2 ^ PREC), Nat.mul_assoc, Nat.mul_comm 3 (3 ^ a0)]

end Q281L
