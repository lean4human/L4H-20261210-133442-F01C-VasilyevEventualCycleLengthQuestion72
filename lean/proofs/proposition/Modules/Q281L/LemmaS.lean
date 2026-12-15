import Q281L.Assemble
import Q281L.CertPiece

/-!
# Q281 round 5: Lemma S (closed walks must come down low)

`T512Int` is the integer form of T512 (`Global4480.logarithm_lower_bound`, discharged in `Q281L.T512`):
`3^a ≤ (a+c)^5·(2^c − 3^a)` when `3^a < 2^c`, and the mirror inequality.  Everything here is core Lean and takes
`T512Int` as a hypothesis.

`lemmaS`: a closed walk of length `n ≥ 1` all of whose steps start at vertices `≥ M`, with `4n ≤ M + 1`, has
`M + 1 ≤ 4n·(a + n)^5` (`a` = number of up-steps).  The walk bounds are those of round 4 (`Q281Growth.lean`),
restated for the `U`, `D` of `Q281Gaps.Core`.
-/

namespace Q281L

open Q281Gaps

/-- integer form of T512 -/
def T512Int : Prop :=
  ∀ a c : Nat, 1 ≤ c → (3 ^ a < 2 ^ c → 3 ^ a ≤ (a + c) ^ 5 * (2 ^ c - 3 ^ a)) ∧
    (2 ^ c < 3 ^ a → 2 ^ c ≤ (a + c) ^ 5 * (3 ^ a - 2 ^ c))

/-- every step of the walk starts at a vertex `≥ M` -/
def allGe (M : Nat) : List Bool → Nat → Prop
  | [], _ => True
  | s :: ss, x => M ≤ x ∧ allGe M ss (step s x)

theorem allGe_append (M : Nat) (a b : List Bool) (x : Nat) :
    allGe M (a ++ b) x ↔ allGe M a x ∧ allGe M b (walk a x) := by
  induction a generalizing x with
  | nil => simp [allGe, walk]
  | cons s ss ih =>
    show (M ≤ x ∧ allGe M (ss ++ b) (step s x)) ↔ (M ≤ x ∧ allGe M ss (step s x)) ∧ allGe M b (walk ss (step s x))
    rw [ih]; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem allGe_upRun (M n x : Nat) (hx : M ≤ x) (h1 : 1 ≤ x) : allGe M (List.replicate n true) x := by
  induction n generalizing x with
  | zero => trivial
  | succ k ih => exact ⟨hx, ih (U x) (Nat.le_trans hx (Nat.le_of_lt (lt_U x h1))) (by have := lt_U x h1; omega)⟩

theorem allGe_downRun (M τ T : Nat) (h : ∀ t, t < τ → M ≤ drun t T) : allGe M (List.replicate τ false) T := by
  induction τ generalizing T with
  | zero => trivial
  | succ k ih => exact ⟨h 0 (by omega), ih (D T) (fun t ht => h (t + 1) (by omega))⟩

theorem walk_lower (ss : List Bool) (x : Nat) : 3 ^ ups ss * x ≤ 2 ^ ss.length * walk ss x := by
  have := carry_id ss x
  omega

theorem walk_upper_high (M : Nat) (ss : List Bool) (x : Nat) (hg : allGe M ss x) :
    2 ^ ss.length * (M + 1) ^ downs ss * (walk ss x + 1) ≤ 3 ^ ups ss * (M + 3) ^ downs ss * (x + 1) := by
  induction ss generalizing x with
  | nil => simp [ups, downs, walk]
  | cons s ss ih =>
    obtain ⟨hx, hrest⟩ := hg
    have ih' := ih (step s x) hrest
    cases s with
    | true =>
      have hU : 2 * (U x + 1) ≤ 3 * (x + 1) := by unfold U; omega
      show 2 ^ (ss.length + 1) * (M + 1) ^ (0 + downs ss) * (walk ss (U x) + 1)
          ≤ 3 ^ (1 + ups ss) * (M + 3) ^ (0 + downs ss) * (x + 1)
      simp only [Nat.zero_add]
      calc 2 ^ (ss.length + 1) * (M + 1) ^ downs ss * (walk ss (U x) + 1)
          = 2 * (2 ^ ss.length * (M + 1) ^ downs ss * (walk ss (U x) + 1)) := by
            rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2 * (3 ^ ups ss * (M + 3) ^ downs ss * (U x + 1)) := Nat.mul_le_mul_left 2 ih'
        _ = 3 ^ ups ss * (M + 3) ^ downs ss * (2 * (U x + 1)) := by ac_rfl
        _ ≤ 3 ^ ups ss * (M + 3) ^ downs ss * (3 * (x + 1)) := Nat.mul_le_mul_left _ hU
        _ = 3 ^ (1 + ups ss) * (M + 3) ^ downs ss * (x + 1) := by
            rw [Nat.pow_add, Nat.pow_one]; ac_rfl
    | false =>
      have hD : 2 * (D x + 1) * (M + 1) ≤ (x + 1) * (M + 3) := by
        have h1 : 2 * (D x + 1) ≤ x + 3 := by unfold D; omega
        calc 2 * (D x + 1) * (M + 1) ≤ (x + 3) * (M + 1) := Nat.mul_le_mul_right _ h1
          _ ≤ (x + 1) * (M + 3) := by
            have : (x + 3) * (M + 1) + 2 * x = (x + 1) * (M + 3) + 2 * M := by
              simp only [Nat.add_mul, Nat.mul_add]; omega
            omega
      show 2 ^ (ss.length + 1) * (M + 1) ^ (1 + downs ss) * (walk ss (D x) + 1)
          ≤ 3 ^ (0 + ups ss) * (M + 3) ^ (1 + downs ss) * (x + 1)
      simp only [Nat.zero_add]
      calc 2 ^ (ss.length + 1) * (M + 1) ^ (1 + downs ss) * (walk ss (D x) + 1)
          = 2 * (M + 1) * (2 ^ ss.length * (M + 1) ^ downs ss * (walk ss (D x) + 1)) := by
            rw [Nat.pow_succ, Nat.pow_add, Nat.pow_one]; ac_rfl
        _ ≤ 2 * (M + 1) * (3 ^ ups ss * (M + 3) ^ downs ss * (D x + 1)) := Nat.mul_le_mul_left _ ih'
        _ = 3 ^ ups ss * (M + 3) ^ downs ss * (2 * (D x + 1) * (M + 1)) := by ac_rfl
        _ ≤ 3 ^ ups ss * (M + 3) ^ downs ss * ((x + 1) * (M + 3)) := Nat.mul_le_mul_left _ hD
        _ = 3 ^ ups ss * (M + 3) ^ (1 + downs ss) * (x + 1) := by
            rw [Nat.pow_add, Nat.pow_one]; ac_rfl

/-- Bernoulli: `(M+3)^c·(M+1) ≤ (M+1)^c·(M+1+4c)` when `4c ≤ M+1` -/
theorem bernoulli3 (M c : Nat) (h : 4 * c ≤ M + 1) : (M + 3) ^ c * (M + 1) ≤ (M + 1) ^ c * (M + 1 + 4 * c) := by
  induction c with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have key : (M + 3) * (M + 1 + 4 * k) ≤ (M + 1) * (M + 1 + 4 * (k + 1)) := by
      have e1 : (M + 3) * (M + 1 + 4 * k) = (M + 1) * (M + 1 + 4 * k) + 2 * (M + 1 + 4 * k) := by
        rw [show M + 3 = (M + 1) + 2 by omega, Nat.add_mul]
      have e2 : (M + 1) * (M + 1 + 4 * (k + 1)) = (M + 1) * (M + 1 + 4 * k) + 4 * (M + 1) := by
        rw [show M + 1 + 4 * (k + 1) = (M + 1 + 4 * k) + 4 by omega, Nat.mul_add, Nat.mul_comm (M + 1) 4]
      omega
    calc (M + 3) ^ (k + 1) * (M + 1) = (M + 3) * ((M + 3) ^ k * (M + 1)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (M + 3) * ((M + 1) ^ k * (M + 1 + 4 * k)) := Nat.mul_le_mul_left _ ih'
      _ = (M + 1) ^ k * ((M + 3) * (M + 1 + 4 * k)) := by ac_rfl
      _ ≤ (M + 1) ^ k * ((M + 1) * (M + 1 + 4 * (k + 1))) := Nat.mul_le_mul_left _ key
      _ = (M + 1) ^ (k + 1) * (M + 1 + 4 * (k + 1)) := by rw [Nat.pow_succ]; ac_rfl

/-- Lemma S: a closed walk whose steps all start at vertices `≥ M` has `M + 1 ≤ 4n(a+n)^5`. -/
theorem lemmaS (h512 : T512Int) (ss : List Bool) (x M : Nat) (hn : 1 ≤ ss.length) (hM : 4 * ss.length ≤ M + 1)
    (hx : 1 ≤ x) (hg : allGe M ss x) (hc : walk ss x = x) :
    M + 1 ≤ 4 * ss.length * (ups ss + ss.length) ^ 5 := by
  have hup := walk_upper_high M ss x hg
  rw [hc] at hup
  have h1 : 2 ^ ss.length * (M + 1) ^ downs ss ≤ 3 ^ ups ss * (M + 3) ^ downs ss :=
    Nat.le_of_mul_le_mul_right hup (by omega)
  have hlow := walk_lower ss x
  rw [hc] at hlow
  have h2 : 3 ^ ups ss ≤ 2 ^ ss.length := Nat.le_of_mul_le_mul_right hlow hx
  have hcn : downs ss ≤ ss.length := by have := ups_add_downs ss; omega
  have hb := bernoulli3 M (downs ss) (by omega)
  have hM1 : 0 < (M + 1) ^ downs ss := Nat.pow_pos (by omega)
  -- 2^n (M+1) ≤ 3^a (M+1+4c)
  have h3 : 2 ^ ss.length * (M + 1) ≤ 3 ^ ups ss * (M + 1 + 4 * downs ss) := by
    refine Nat.le_of_mul_le_mul_left ?_ hM1
    calc (M + 1) ^ downs ss * (2 ^ ss.length * (M + 1))
        = (2 ^ ss.length * (M + 1) ^ downs ss) * (M + 1) := by ac_rfl
      _ ≤ (3 ^ ups ss * (M + 3) ^ downs ss) * (M + 1) := Nat.mul_le_mul_right _ h1
      _ = 3 ^ ups ss * ((M + 3) ^ downs ss * (M + 1)) := by ac_rfl
      _ ≤ 3 ^ ups ss * ((M + 1) ^ downs ss * (M + 1 + 4 * downs ss)) := Nat.mul_le_mul_left _ hb
      _ = (M + 1) ^ downs ss * (3 ^ ups ss * (M + 1 + 4 * downs ss)) := by ac_rfl
  have hne : 3 ^ ups ss ≠ 2 ^ ss.length := by
    rcases Nat.eq_zero_or_pos (ups ss) with h0 | h0
    · rw [h0]; intro h
      have : 2 ≤ 2 ^ ss.length := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ ss.length := Nat.pow_le_pow_right (by decide) hn
      simp at h; omega
    · exact three_pow_ne_two_pow _ _ h0
  have hlt : 3 ^ ups ss < 2 ^ ss.length := Nat.lt_of_le_of_ne h2 hne
  have hT := (h512 (ups ss) ss.length hn).1 hlt
  generalize hK : (ups ss + ss.length) ^ 5 = K at hT ⊢
  generalize 3 ^ ups ss = A3 at h3 hlt hT
  generalize 2 ^ ss.length = N2 at h3 hlt hT
  obtain ⟨Δ, rfl⟩ : ∃ Δ, N2 = A3 + Δ := ⟨N2 - A3, by omega⟩
  have hΔ : 0 < Δ := by omega
  rw [Nat.add_sub_cancel_left] at hT
  -- (A3 + Δ)(M+1) ≤ A3 (M + 1 + 4c)  ⇒  Δ (M+1) ≤ 4c·A3 ≤ 4c·K·Δ
  have h4 : Δ * (M + 1) ≤ 4 * downs ss * A3 := by
    have : (A3 + Δ) * (M + 1) = A3 * (M + 1) + Δ * (M + 1) := Nat.add_mul _ _ _
    have : A3 * (M + 1 + 4 * downs ss) = A3 * (M + 1) + A3 * (4 * downs ss) := Nat.mul_add _ _ _
    have : A3 * (4 * downs ss) = 4 * downs ss * A3 := Nat.mul_comm _ _
    omega
  have h5 : Δ * (M + 1) ≤ Δ * (4 * downs ss * K) :=
    calc Δ * (M + 1) ≤ 4 * downs ss * A3 := h4
      _ ≤ 4 * downs ss * (K * Δ) := Nat.mul_le_mul_left _ hT
      _ = Δ * (4 * downs ss * K) := by ac_rfl
  have h6 := Nat.le_of_mul_le_mul_left h5 hΔ
  calc M + 1 ≤ 4 * downs ss * K := h6
    _ ≤ 4 * ss.length * K := Nat.mul_le_mul_right _ (by omega)

end Q281L
