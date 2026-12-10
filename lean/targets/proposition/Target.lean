import Mathlib.Dynamics.PeriodicPts.Defs

open scoped Function

/-- The positive integers of Definition 1.1. -/
def VasilyevQuestion72.P : Set ℕ := {x | 0 < x}

/-- The up step, given by the ceiling of three halves of the input. -/
def VasilyevQuestion72.U (x : ℕ) : ℕ := (3 * x + 1) / 2

/-- The down step, given by the ceiling of half of the input. -/
def VasilyevQuestion72.D (x : ℕ) : ℕ := (x + 1) / 2

/-- The map from Definition 1.1, evaluated on the positive integers. -/
noncomputable def VasilyevQuestion72.T (S : Set ℕ) (x : ℕ) : ℕ := by
  classical
  exact if x ∈ S then VasilyevQuestion72.U x else VasilyevQuestion72.D x

/-- Every sufficiently large length is a least positive period for some choice of S. -/
def wishpool_target_prop : Prop :=
  ∃ L : ℕ, 0 < L ∧
    ∀ ℓ : ℕ, L ≤ ℓ →
      ∃ S : Set ℕ, S ⊆ VasilyevQuestion72.P ∧
        ∃ x : ℕ, x ∈ VasilyevQuestion72.P ∧
          (VasilyevQuestion72.T S)^[ℓ] x = x ∧
          ∀ k : ℕ, 0 < k → k < ℓ → (VasilyevQuestion72.T S)^[k] x ≠ x
