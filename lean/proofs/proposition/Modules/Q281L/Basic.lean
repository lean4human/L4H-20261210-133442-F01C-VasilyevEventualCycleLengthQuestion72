import Q281Gaps.Core

/-!
# Q281 round 5: walks, carries and the integer collision criterion

Core Lean only. `U`, `D` and `IsCycle` are those of `Q281Gaps.Core` (round 3), so the existence theorems of this
round and the absence theorems of round 3 speak about the same graph.

* `walk ss x`: end vertex of the walk from `x` along the steps `ss` (`true` = U, `false` = D).
* `carry x ss`: the carry of the walk; `carry_id`: `2^|ss| · walk ss x = 3^(ups ss) · x + carry x ss`.
* `iterD_ceil`: `D^τ(T) = ⌈T / 2^τ⌉`; `drun_eq_iff`: `D^τ(T) = v ↔ (v-1)·2^τ < T ≤ v·2^τ` for `v ≥ 1`.
* `lemmaC`: the only exponent `N` with `(v-1)·2^N < 3^d·v + C ≤ v·2^N` (when `C ≤ (v-2)·3^d`, `v ≥ 3`, `d ≥ 1`)
  is the bit length `c` of `3^d`, and then `(v-1)(2^c - 3^d) < 3^d + C ≤ ...` and `C ≤ v(2^c - 3^d)`.
-/

namespace Q281L

open Q281Gaps

/-- one step: `true` is an up-step U, `false` a down-step D -/
def step (s : Bool) (x : Nat) : Nat := if s then U x else D x

/-- the end vertex of the walk that applies the steps of the list from its head -/
def walk : List Bool → Nat → Nat
  | [], x => x
  | s :: ss, x => walk ss (step s x)

/-- number of up-steps -/
def ups : List Bool → Nat
  | [] => 0
  | s :: ss => (if s then 1 else 0) + ups ss

/-- number of down-steps -/
def downs : List Bool → Nat
  | [] => 0
  | s :: ss => (if s then 0 else 1) + downs ss

/-- the carry of a walk: `carry x (s :: ss) = (x mod 2)·3^(ups ss) + 2·carry (step s x) ss` -/
def carry : Nat → List Bool → Nat
  | _, [] => 0
  | x, s :: ss => (x % 2) * 3 ^ ups ss + 2 * carry (step s x) ss

/-- the vertices of a walk, start and end included -/
def verts : List Bool → Nat → List Nat
  | [], x => [x]
  | s :: ss, x => x :: verts ss (step s x)

theorem two_mul_U (x : Nat) : 2 * U x = 3 * x + x % 2 := by unfold U; omega
theorem two_mul_D (x : Nat) : 2 * D x = x + x % 2 := by unfold D; omega

theorem two_mul_step (s : Bool) (x : Nat) : 2 * step s x = (if s then 3 else 1) * x + x % 2 := by
  cases s
  · simp only [step, Bool.false_eq_true, ite_false, Nat.one_mul]; exact two_mul_D x
  · simp only [step, ite_true]; exact two_mul_U x

theorem ups_append (l1 l2 : List Bool) : ups (l1 ++ l2) = ups l1 + ups l2 := by
  induction l1 with
  | nil => simp [ups]
  | cons s ss ih => simp only [List.cons_append, ups, ih]; omega

theorem downs_append (l1 l2 : List Bool) : downs (l1 ++ l2) = downs l1 + downs l2 := by
  induction l1 with
  | nil => simp [downs]
  | cons s ss ih => simp only [List.cons_append, downs, ih]; omega

theorem ups_add_downs (ss : List Bool) : ups ss + downs ss = ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => cases s <;> simp only [ups, downs, List.length_cons] <;> simp <;> omega

theorem ups_le_length (ss : List Bool) : ups ss ≤ ss.length := by
  have := ups_add_downs ss; omega

theorem walk_append (l1 l2 : List Bool) (x : Nat) : walk (l1 ++ l2) x = walk l2 (walk l1 x) := by
  induction l1 generalizing x with
  | nil => rfl
  | cons s ss ih => exact ih (step s x)

/-- The carry identity. -/
theorem carry_id (ss : List Bool) (x : Nat) : 2 ^ ss.length * walk ss x = 3 ^ ups ss * x + carry x ss := by
  induction ss generalizing x with
  | nil => simp [walk, ups, carry]
  | cons s ss ih =>
    have ih' := ih (step s x)
    have h2 := two_mul_step s x
    have key : 3 ^ ups ss * ((if s then 3 else 1) * x + x % 2)
        = 3 ^ ((if s then 1 else 0) + ups ss) * x + (x % 2) * 3 ^ ups ss := by
      cases s
      · simp only [Bool.false_eq_true, ite_false, Nat.one_mul, Nat.zero_add]; grind
      · simp only [ite_true, Nat.pow_add, Nat.pow_one]; grind
    show 2 ^ (ss.length + 1) * walk ss (step s x)
        = 3 ^ ((if s then 1 else 0) + ups ss) * x + ((x % 2) * 3 ^ ups ss + 2 * carry (step s x) ss)
    calc 2 ^ (ss.length + 1) * walk ss (step s x)
        = 2 * (2 ^ ss.length * walk ss (step s x)) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ ss.length) 2, Nat.mul_assoc]
      _ = 3 ^ ups ss * (2 * step s x) + 2 * carry (step s x) ss := by
          rw [ih', Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ ups ss), Nat.mul_assoc]
      _ = 3 ^ ups ss * ((if s then 3 else 1) * x + x % 2) + 2 * carry (step s x) ss := by rw [h2]
      _ = _ := by rw [key, Nat.add_assoc]

theorem carry_append (l1 l2 : List Bool) (x : Nat) :
    carry x (l1 ++ l2) = 3 ^ ups l2 * carry x l1 + 2 ^ l1.length * carry (walk l1 x) l2 := by
  induction l1 generalizing x with
  | nil => simp [carry, walk]
  | cons s ss ih =>
    show (x % 2) * 3 ^ ups (ss ++ l2) + 2 * carry (step s x) (ss ++ l2)
        = 3 ^ ups l2 * ((x % 2) * 3 ^ ups ss + 2 * carry (step s x) ss)
          + 2 ^ (ss.length + 1) * carry (walk ss (step s x)) l2
    rw [ih, ups_append, Nat.pow_add, Nat.pow_succ]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    omega

theorem verts_length (ss : List Bool) (x : Nat) : (verts ss x).length = ss.length + 1 := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => simp only [verts, List.length_cons, ih]

/-! ## Down-runs -/

/-- `D^τ(T)` -/
def drun (τ T : Nat) : Nat := walk (List.replicate τ false) T

theorem drun_succ (τ T : Nat) : drun (τ + 1) T = drun τ (D T) := rfl

theorem drun_succ' (τ T : Nat) : drun (τ + 1) T = D (drun τ T) := by
  induction τ generalizing T with
  | zero => rfl
  | succ k ih => rw [drun_succ, ih (D T), ← drun_succ]

theorem iterD_ceil (τ T : Nat) : drun τ T = (T + 2 ^ τ - 1) / 2 ^ τ := by
  induction τ generalizing T with
  | zero => simp [drun, walk]
  | succ k ih =>
    rw [drun_succ', ih]
    unfold D
    have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have e1 : (T + 2 ^ k - 1) / 2 ^ k + 1 = (T + 2 ^ k - 1 + 2 ^ k) / 2 ^ k := by
      rw [Nat.add_div_right _ hp]
    rw [e1, Nat.div_div_eq_div_mul, Nat.pow_succ]
    congr 1
    omega

/-- `D^τ(T) = v` iff `(v-1)·2^τ < T ≤ v·2^τ`, for `v ≥ 1`. -/
theorem drun_eq_iff (τ T v : Nat) (hv : 1 ≤ v) : drun τ T = v ↔ (v - 1) * 2 ^ τ < T ∧ T ≤ v * 2 ^ τ := by
  rw [iterD_ceil]
  have hp : 0 < 2 ^ τ := Nat.pow_pos (by decide)
  have e1 : (v - 1) * 2 ^ τ + 2 ^ τ = v * 2 ^ τ := by
    rw [← Nat.succ_mul]; congr 1; omega
  have e2 : (v + 1) * 2 ^ τ = v * 2 ^ τ + 2 ^ τ := by rw [Nat.succ_mul]
  constructor
  · intro h
    have h1 : v ≤ (T + 2 ^ τ - 1) / 2 ^ τ := by omega
    have h2 : (T + 2 ^ τ - 1) / 2 ^ τ < v + 1 := by omega
    rw [Nat.le_div_iff_mul_le hp] at h1
    rw [Nat.div_lt_iff_lt_mul hp] at h2
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    apply Nat.le_antisymm
    · have : (T + 2 ^ τ - 1) / 2 ^ τ < v + 1 := by
        rw [Nat.div_lt_iff_lt_mul hp]; omega
      omega
    · rw [Nat.le_div_iff_mul_le hp]; omega

/-! ## The integer collision criterion (Lemma C) -/

theorem three_pow_mod_two (d : Nat) : 3 ^ d % 2 = 1 := by
  rw [Nat.pow_mod]; simp

theorem three_pow_ne_two_pow (d N : Nat) (hd : 1 ≤ d) : 3 ^ d ≠ 2 ^ N := by
  intro h
  have h3 := three_pow_mod_two d
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : 3 ≤ 3 ^ d := by
      calc 3 = 3 ^ 1 := by rfl
        _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd
    rw [h] at this; simp at this
  · rw [h] at h3
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.pow_succ, Nat.mul_mod_left] at h3; exact absurd h3 (by decide)

/-- Lemma C, integer form.  If `(v-1)·2^N < 3^d·v + C ≤ v·2^N` with `v ≥ 3`, `d ≥ 1` and `C ≤ (v-2)·3^d`, then
`3^d < 2^N < 2·3^d` (so `N` is the bit length of `3^d`), `(v-1)·(2^N - 3^d) < 3^d + C` and `C ≤ v·(2^N - 3^d)`. -/
theorem lemmaC (v d C N : Nat) (hv : 3 ≤ v) (hd : 1 ≤ d) (hC : C ≤ (v - 2) * 3 ^ d)
    (h1 : (v - 1) * 2 ^ N < 3 ^ d * v + C) (h2 : 3 ^ d * v + C ≤ v * 2 ^ N) :
    3 ^ d < 2 ^ N ∧ 2 ^ N < 2 * 3 ^ d ∧ (v - 1) * (2 ^ N - 3 ^ d) < 3 ^ d + C ∧ C ≤ v * (2 ^ N - 3 ^ d) := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 3 := ⟨v - 3, by omega⟩
  have e1 : w + 3 - 2 = w + 1 := by omega
  have e2 : w + 3 - 1 = w + 2 := by omega
  rw [e1] at hC
  rw [e2] at h1 ⊢
  have hle : 3 ^ d ≤ 2 ^ N := by
    have : (w + 3) * 3 ^ d ≤ (w + 3) * 2 ^ N := by rw [Nat.mul_comm (w + 3) (3 ^ d)]; omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hlt : 3 ^ d < 2 ^ N := Nat.lt_of_le_of_ne hle (three_pow_ne_two_pow d N hd)
  have hup : 2 ^ N < 2 * 3 ^ d := by
    have e : 3 ^ d * (w + 3) + (w + 1) * 3 ^ d = (w + 2) * (2 * 3 ^ d) := by grind
    have : (w + 2) * 2 ^ N < (w + 2) * (2 * 3 ^ d) := by
      have := Nat.add_le_add_left hC (3 ^ d * (w + 3)); omega
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, 2 ^ N = 3 ^ d + Δ := ⟨2 ^ N - 3 ^ d, by omega⟩
  have eΔ : 2 ^ N - 3 ^ d = Δ := by omega
  rw [eΔ]
  rw [hΔ] at h1 h2
  refine ⟨hlt, hup, ?_, ?_⟩
  · have e : (w + 2) * (3 ^ d + Δ) = (w + 2) * Δ + (w + 2) * 3 ^ d := by grind
    have e' : 3 ^ d * (w + 3) = (w + 2) * 3 ^ d + 3 ^ d := by grind
    omega
  · have e : (w + 3) * (3 ^ d + Δ) = (w + 3) * Δ + 3 ^ d * (w + 3) := by grind
    omega

end Q281L
