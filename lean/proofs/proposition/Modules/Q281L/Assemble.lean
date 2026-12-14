import Q281L.CertDefs

/-!
# Q281 round 5: assembling a simple cycle from a path, an up-walk and a down-run

`cycle_of_parts`: if a path `π` leads from `y` to `x`, a walk `σ` leads from `x` to a top `T`, the down-run `D^s`
from `T` lands on `y`, and the three vertex blocks `B1 = (verts π y).dropLast`, `B2 = (verts σ x).dropLast`,
`B3 = [T, D T, …, D^(s-1) T]` are duplicate-free and pairwise disjoint, then there is a simple cycle of length
`|π| + |σ| + s`.  Core Lean only.
-/

namespace Q281L

open Q281Gaps

/-! ## Monotonicity of U, D and their runs -/

theorem lt_U (x : Nat) (hx : 1 ≤ x) : x < U x := by unfold U; omega
theorem D_lt (x : Nat) (hx : 2 ≤ x) : D x < x := by unfold D; omega
theorem D_le (x : Nat) : D x ≤ x ∨ x = 0 := by unfold D; omega
theorem U_mono {x x' : Nat} (h : x ≤ x') : U x ≤ U x' := by unfold U; omega
theorem D_mono {x x' : Nat} (h : x ≤ x') : D x ≤ D x' := by unfold D; omega

theorem iterU_succ' (n x : Nat) : iterU (n + 1) x = U (iterU n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => show iterU (k + 1) (U x) = U (iterU (k + 1) x); rw [ih]; rfl

theorem walk_replicate_true (n x : Nat) : walk (List.replicate n true) x = iterU n x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => exact ih (U x)

theorem iterU_ge (n x : Nat) (hx : 1 ≤ x) : x ≤ iterU n x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [iterU_succ']; exact Nat.le_trans ih (Nat.le_of_lt (lt_U _ (by omega)))

theorem iterU_lt (i j x : Nat) (hx : 1 ≤ x) (h : i < j) : iterU i x < iterU j x := by
  induction j with
  | zero => omega
  | succ k ih =>
    rw [iterU_succ']
    have h1 := lt_U (iterU k x) (Nat.le_trans hx (iterU_ge k x hx))
    rcases Nat.lt_or_ge i k with hik | hik
    · exact Nat.lt_trans (ih hik) h1
    · have : i = k := by omega
      subst this; exact h1

theorem iterU_mono (i j x : Nat) (hx : 1 ≤ x) (h : i ≤ j) : iterU i x ≤ iterU j x := by
  rcases Nat.lt_or_ge i j with h' | h'
  · exact Nat.le_of_lt (iterU_lt i j x hx h')
  · have : i = j := by omega
    subst this; exact Nat.le_refl _

theorem iterU_add (i j x : Nat) : iterU (i + j) x = iterU j (iterU i x) := by
  induction j with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, iterU_succ', iterU_succ', ih]

theorem drun_le_succ (τ T : Nat) : drun (τ + 1) T ≤ drun τ T := by
  rw [drun_succ']; unfold D; omega

theorem drun_anti (τ τ' T : Nat) (h : τ ≤ τ') : drun τ' T ≤ drun τ T := by
  induction τ' with
  | zero => have : τ = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge τ (k + 1) with h' | h'
    · exact Nat.le_trans (drun_le_succ k T) (ih (by omega))
    · have : τ = k + 1 := by omega
      subst this; exact Nat.le_refl _

theorem drun_strict (τ τ' T : Nat) (h : τ < τ') (h2 : 2 ≤ drun τ' T) : drun τ' T < drun τ T := by
  have h1 : drun τ' T ≤ drun (τ + 1) T := drun_anti (τ + 1) τ' T h
  have h3 : 2 ≤ drun τ T := Nat.le_trans h2 (drun_anti τ τ' T (by omega))
  rw [drun_succ'] at h1
  have := D_lt (drun τ T) h3
  omega

theorem drun_add (τ τ' T : Nat) : drun (τ + τ') T = drun τ' (drun τ T) := by
  unfold drun; rw [← List.replicate_append_replicate, walk_append]

/-! ## Vertex lists -/

theorem verts_ne_nil (ss : List Bool) (x : Nat) : verts ss x ≠ [] := by
  cases ss <;> simp [verts]

theorem verts_append (a b : List Bool) (x : Nat) :
    verts (a ++ b) x = (verts a x).dropLast ++ verts b (walk a x) := by
  induction a generalizing x with
  | nil => simp [verts, walk]
  | cons s ss ih =>
    show x :: verts (ss ++ b) (step s x) = (x :: verts ss (step s x)).dropLast ++ verts b (walk ss (step s x))
    rw [ih, List.dropLast_cons_of_ne_nil (verts_ne_nil ss _)]
    rfl

theorem verts_getD_zero (ss : List Bool) (x : Nat) : (verts ss x).getD 0 0 = x := by
  cases ss <;> rfl

theorem verts_getD_succ (ss : List Bool) (x k : Nat) (hk : k < ss.length) :
    (verts ss x).getD (k + 1) 0 = step (ss.getD k false) ((verts ss x).getD k 0) := by
  induction ss generalizing x k with
  | nil => simp at hk
  | cons s ss ih =>
    cases k with
    | zero =>
      show (verts ss (step s x)).getD 0 0 = step s x
      exact verts_getD_zero ss _
    | succ k =>
      show (verts ss (step s x)).getD (k + 1) 0 = step (ss.getD k false) ((verts ss (step s x)).getD k 0)
      exact ih (step s x) k (by simp at hk; omega)

theorem verts_getD_length (ss : List Bool) (x : Nat) : (verts ss x).getD ss.length 0 = walk ss x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => exact ih (step s x)

theorem verts_replicate_false (n T : Nat) :
    verts (List.replicate n false) T = (List.range (n + 1)).map (fun τ => drun τ T) := by
  induction n generalizing T with
  | zero => rfl
  | succ k ih =>
    show T :: verts (List.replicate k false) (D T) = _
    rw [ih (D T)]
    rw [List.range_succ_eq_map (n := k + 1), List.map_cons, List.map_map]
    rfl

theorem verts_replicate_true (n x : Nat) :
    verts (List.replicate n true) x = (List.range (n + 1)).map (fun i => iterU i x) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    show x :: verts (List.replicate k true) (U x) = _
    rw [ih (U x)]
    rw [List.range_succ_eq_map (n := k + 1), List.map_cons, List.map_map]
    rfl

theorem range_succ_dropLast (n : Nat) : (List.range (n + 1)).dropLast = List.range n := by
  rw [List.range_succ, List.dropLast_concat]

theorem mem_drunList (s T v : Nat) :
    v ∈ (verts (List.replicate s false) T).dropLast ↔ ∃ τ, τ < s ∧ v = drun τ T := by
  rw [verts_replicate_false, ← List.map_dropLast, range_succ_dropLast, List.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, List.mem_range.1 hτ, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, List.mem_range.2 hτ, rfl⟩

theorem mem_upList (n x v : Nat) :
    v ∈ (verts (List.replicate n true) x).dropLast ↔ ∃ i, i < n ∧ v = iterU i x := by
  rw [verts_replicate_true, ← List.map_dropLast, range_succ_dropLast, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.1 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, List.mem_range.2 hi, rfl⟩

/-- a list whose map is injective on its (duplicate-free) index list is duplicate-free -/
theorem nodup_map_range (n : Nat) (f : Nat → Nat) (hf : ∀ i j, i < j → j < n → f i ≠ f j) :
    ((List.range n).map f).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih (fun i j hij hj => hf i j hij (by omega)), by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_range, List.map_cons, List.map_nil, List.mem_singleton] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    rw [hb]
    exact hf i k hi (by omega)

theorem nodup_upList (n x : Nat) (hx : 1 ≤ x) : (verts (List.replicate n true) x).dropLast.Nodup := by
  rw [verts_replicate_true, ← List.map_dropLast, range_succ_dropLast]
  exact nodup_map_range n _ (fun i j hij _ => Nat.ne_of_lt (iterU_lt i j x hx hij))

theorem nodup_drunList (s T : Nat) (h2 : 2 ≤ drun s T) : (verts (List.replicate s false) T).dropLast.Nodup := by
  rw [verts_replicate_false, ← List.map_dropLast, range_succ_dropLast]
  refine nodup_map_range s _ (fun i j hij hj => ?_)
  have := drun_strict i j T hij (Nat.le_trans h2 (drun_anti j s T (by omega)))
  exact Nat.ne_of_gt this

/-! ## From a closed word with distinct vertices to `IsCycle` -/

theorem getD_mem' (t : List Nat) (j : Nat) (hj : j < t.length) : t.getD j 0 ∈ t := by
  induction t generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j => rw [List.getD_cons_succ]; exact List.mem_cons_of_mem _ (ih j (by simp at hj; omega))

theorem nodup_getD_ne : ∀ (L : List Nat), L.Nodup → ∀ i j, i < j → j < L.length → L.getD i 0 ≠ L.getD j 0
  | [], _, _, _, _, hj => by simp at hj
  | a :: t, hnd, i, j, hij, hj => by
    rw [List.nodup_cons] at hnd
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [List.getD_cons_succ]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      intro h
      exact hnd.1 (h ▸ getD_mem' t j' (by simp at hj; omega))
    | succ i =>
      rw [List.getD_cons_succ]
      exact nodup_getD_ne t hnd.2 i j' (by omega) (by simp at hj; omega)

theorem getD_dropLast (L : List Nat) (i : Nat) (hi : i + 1 < L.length) : L.dropLast.getD i 0 = L.getD i 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have ht : t ≠ [] := by intro h; subst h; simp at hi
    rw [List.dropLast_cons_of_ne_nil ht]
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, List.getD_cons_succ]; exact ih i (by simp at hi; omega)

theorem cycle_of_word (σ : List Bool) (y : Nat) (hw : walk σ y = y) (hl : 1 ≤ σ.length)
    (hnd : (verts σ y).dropLast.Nodup) :
    IsCycle (fun i => (verts σ y).getD (i % σ.length) 0) σ.length := by
  have hlen := verts_length σ y
  constructor
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    have hk : i % σ.length < σ.length := Nat.mod_lt _ (by omega)
    have hstep : ∀ k, k < σ.length →
        (verts σ y).getD (k + 1) 0 = U ((verts σ y).getD k 0) ∨
        (verts σ y).getD (k + 1) 0 = D ((verts σ y).getD k 0) := by
      intro k hk'
      rw [verts_getD_succ σ y k hk']
      cases σ.getD k false
      · right; rfl
      · left; rfl
    show (verts σ y).getD ((i + 1) % σ.length) 0 = U ((verts σ y).getD (i % σ.length) 0) ∨
      (verts σ y).getD ((i + 1) % σ.length) 0 = D ((verts σ y).getD (i % σ.length) 0)
    have e1 : (i + 1) % σ.length = (i % σ.length + 1) % σ.length := by rw [Nat.mod_add_mod]
    rw [e1]
    by_cases hlt : i % σ.length + 1 < σ.length
    · rw [Nat.mod_eq_of_lt hlt]; exact hstep _ hk
    · have e2 : i % σ.length + 1 = σ.length := by omega
      rw [e2, Nat.mod_self, verts_getD_zero]
      have := hstep _ hk
      rw [e2, verts_getD_length, hw] at this
      exact this
  · intro i j hi hj e
    simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
    have hdl : (verts σ y).dropLast.length = σ.length := by rw [List.length_dropLast, hlen]; omega
    rw [← getD_dropLast _ i (by omega), ← getD_dropLast _ j (by omega)] at e
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (nodup_getD_ne _ hnd i j h (by omega))
    · exact h
    · exact absurd e.symm (nodup_getD_ne _ hnd j i h (by omega))

/-- the cycle assembled from a path `π` (from `y` to `x`), a walk `σ` (from `x` to `T`) and the down-run `D^s`
from `T` back to `y` -/
theorem cycle_of_parts (y x : Nat) (π σ : List Bool) (s : Nat) (hπ : walk π y = x) (hs : 1 ≤ s)
    (hy : 2 ≤ y) (hland : drun s (walk σ x) = y)
    (hB1 : (verts π y).dropLast.Nodup) (hB2 : (verts σ x).dropLast.Nodup)
    (h12 : ∀ a, a ∈ (verts π y).dropLast → ∀ b, b ∈ (verts σ x).dropLast → a ≠ b)
    (h13 : ∀ a, a ∈ (verts π y).dropLast → ∀ τ, τ < s → a ≠ drun τ (walk σ x))
    (h23 : ∀ a, a ∈ (verts σ x).dropLast → ∀ τ, τ < s → a ≠ drun τ (walk σ x)) :
    ∃ c, IsCycle c (π.length + σ.length + s) := by
  let w := π ++ σ ++ List.replicate s false
  have hwl : w.length = π.length + σ.length + s := by simp [w]; omega
  have hww : walk w y = y := by
    simp only [w, walk_append, hπ]; exact hland
  have hverts : (verts w y).dropLast =
      (verts π y).dropLast ++ ((verts σ x).dropLast ++ (verts (List.replicate s false) (walk σ x)).dropLast) := by
    simp only [w, verts_append, walk_append, hπ]
    rw [List.dropLast_append_of_ne_nil (verts_ne_nil _ _), List.dropLast_append_of_ne_nil (verts_ne_nil _ _)]
    simp [List.append_assoc]
  have hnd : (verts w y).dropLast.Nodup := by
    rw [hverts, List.nodup_append, List.nodup_append]
    have hy2 : 2 ≤ drun s (walk σ x) := hland ▸ hy
    refine ⟨hB1, ⟨hB2, nodup_drunList s _ hy2, ?_⟩, ?_⟩
    · intro a ha b hb
      obtain ⟨τ, hτ, rfl⟩ := (mem_drunList s _ b).1 hb
      exact h23 a ha τ hτ
    · intro a ha b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h12 a ha b hb
      · obtain ⟨τ, hτ, rfl⟩ := (mem_drunList s _ b).1 hb
        exact h13 a ha τ hτ
  exact ⟨_, hwl ▸ cycle_of_word w y hww (by omega) hnd⟩

end Q281L
