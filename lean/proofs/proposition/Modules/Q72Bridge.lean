import Target
import Q281T512
import Q281L.DGeneral

/-!
# Vasilyev's Question 7.2: every sufficiently large length is a least period

`Q281L.cycle_all` (helper modules `Q281Gaps.Core`, `Q281L.*`) builds, for every `l ≥ 169`, a simple cycle of length
`l` in the up-down graph `x → U x = (3x+1)/2`, `x → D x = (x+1)/2`, assuming the integer form `Q281L.T512Int` of an
explicit linear-forms bound: `3^a ≤ (a+c)^5·(2^c − 3^a)` when `3^a < 2^c`, and symmetrically. `Q281L.t512Int`
(helper module `Q281T512`) proves it from `Global4480.logarithm_lower_bound`,
`H^(-112/25) ≤ |p + a·log 2 + b·log 3|` for integers with `H = max |a| |b| ≥ 2` (helper modules of the `Global4480`
chain).

The bridge: the up-set of a simple cycle `c` of length `l ≥ 2`, `S = {v > 0 : some step of the cycle at v is U}`, is
well defined because `U v ≠ D v` for `v > 0` and the cycle visits each vertex once per period; then `T_S` follows the
cycle, so `c 0` has least period `l`. Hence the target holds with `L = 169`.
-/

namespace Q72Bridge

open Q281Gaps

/-- the vertices of the cycle at which it steps up -/
def upSet (c : ℕ → ℕ) (l : ℕ) : Set ℕ :=
  {v | 0 < v ∧ ∃ i, i < l ∧ c i = v ∧ c (i + 1) = U v}

theorem U_ne_D {v : ℕ} (hv : 0 < v) : U v ≠ D v := by
  unfold U D; omega

theorem mod_succ (l i : ℕ) : (i % l + 1) % l = (i + 1) % l := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem next_mod {c : ℕ → ℕ} {l : ℕ} (hc : IsCycle c l) (i : ℕ) : c (i % l + 1) = c (i + 1) := by
  rw [← hc.mod (i % l + 1), mod_succ, hc.mod]

theorem pos_of_cycle {c : ℕ → ℕ} {l : ℕ} (hc : IsCycle c l) (hl : 2 ≤ l) (i : ℕ) : 0 < c i := by
  rcases Nat.eq_zero_or_pos (c i) with h0 | h
  · exfalso
    have h1 : c (i + 1) = 0 := by
      rcases hc.step i with h | h <;> rw [h, h0] <;> rfl
    have e : c (i % l) = c ((i + 1) % l) := by rw [hc.mod, hc.mod, h0, h1]
    have := hc.inj (i % l) ((i + 1) % l) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
    exact mod_add_ne l i 1 (by omega) (by omega) this.symm
  · exact h

theorem T_step {c : ℕ → ℕ} {l : ℕ} (hc : IsCycle c l) (hl : 2 ≤ l) (i : ℕ) :
    VasilyevQuestion72.T (upSet c l) (c i) = c (i + 1) := by
  have hpos := pos_of_cycle hc hl i
  have hl0 : 0 < l := by omega
  unfold VasilyevQuestion72.T
  by_cases hU : c (i + 1) = U (c i)
  · have hmem : c i ∈ upSet c l :=
      ⟨hpos, i % l, Nat.mod_lt _ hl0, hc.mod i, by rw [next_mod hc, hU]⟩
    rw [if_pos hmem, hU]
    rfl
  · have hD : c (i + 1) = D (c i) := (hc.step i).resolve_left hU
    have hnot : c i ∉ upSet c l := by
      rintro ⟨_, j, hj, hcj, hj1⟩
      have hji : j = i % l := hc.inj j (i % l) hj (Nat.mod_lt _ hl0) (by rw [hcj, hc.mod])
      rw [hji, next_mod hc] at hj1
      exact hU hj1
    rw [if_neg hnot, hD]
    rfl

theorem iter_eq {c : ℕ → ℕ} {l : ℕ} (hc : IsCycle c l) (hl : 2 ≤ l) :
    ∀ n, (VasilyevQuestion72.T (upSet c l))^[n] (c 0) = c n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_step hc hl]

/-- a simple cycle of length `l ≥ 2` gives a set `S ⊆ P` and a point of least period `l` -/
theorem of_cycle {c : ℕ → ℕ} {l : ℕ} (hc : IsCycle c l) (hl : 2 ≤ l) :
    ∃ S : Set ℕ, S ⊆ VasilyevQuestion72.P ∧
      ∃ x : ℕ, x ∈ VasilyevQuestion72.P ∧
        (VasilyevQuestion72.T S)^[l] x = x ∧
        ∀ k : ℕ, 0 < k → k < l → (VasilyevQuestion72.T S)^[k] x ≠ x := by
  refine ⟨upSet c l, fun v hv => hv.1, c 0, pos_of_cycle hc hl 0, ?_, ?_⟩
  · rw [iter_eq hc hl]
    have := hc.per 0
    rwa [Nat.zero_add] at this
  · intro k hk0 hkl h
    rw [iter_eq hc hl] at h
    have := hc.inj k 0 hkl (by omega) h
    omega

/-- The target statement with `L = 169`. -/
theorem target_proved : ∃ L : ℕ, 0 < L ∧
    ∀ ℓ : ℕ, L ≤ ℓ →
      ∃ S : Set ℕ, S ⊆ VasilyevQuestion72.P ∧
        ∃ x : ℕ, x ∈ VasilyevQuestion72.P ∧
          (VasilyevQuestion72.T S)^[ℓ] x = x ∧
          ∀ k : ℕ, 0 < k → k < ℓ → (VasilyevQuestion72.T S)^[k] x ≠ x :=
  ⟨169, by decide, fun ℓ hℓ => by
    obtain ⟨c, hc⟩ := Q281L.cycle_all Q281L.t512Int ℓ hℓ
    exact of_cycle hc (by omega)⟩

end Q72Bridge
