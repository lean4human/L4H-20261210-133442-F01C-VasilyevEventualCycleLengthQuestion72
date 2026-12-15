import Q281L.DIneq

/-!
# Q281 round 5: the detour route and one detour block

* `route e v`: from `v`, with `e` up-steps to go, step up unless the next up-step lands on a candidate
  (`cand e' (U v)` with `e'` up-steps after it); at a candidate go down `b = bdet (U v)` steps instead and then up.
* `route_split`: the route is a pure up-run, or `U^k`, then the first detour `D^b U`, then a route again.
* `SafeAll q ω`: every vertex of the walk (except the end) is `Safe` for its own suffix.
* `combine`: duplicate-free vertices of `U^K D^b U ω'` from those of `ω'`, by Lemma S above the detour bottom.
* `combine_safe`: the up-run vertices (classes R and R') and the down-run vertices (class Dr) are safe.
-/

namespace Q281L

open Q281Gaps

/-- the detour route -/
def route : Nat → Nat → List Bool
  | 0, _ => []
  | e + 1, v =>
    if cand e (U v) = true then
      List.replicate (bdet (U v)) false ++ true :: route e (U (drun (bdet (U v)) v))
    else true :: route e (U v)

theorem ups_route (e v : Nat) : ups (route e v) = e := by
  induction e generalizing v with
  | zero => rfl
  | succ e ih =>
    by_cases hc : cand e (U v) = true
    · have hr : route (e + 1) v = List.replicate (bdet (U v)) false ++ true :: route e (U (drun (bdet (U v)) v)) := by
        show (if cand e (U v) = true then _ else _) = _; rw [if_pos hc]
      rw [hr, ups_append, ups_replicate_false, ups_cons_true, ih]; omega
    · have hr : route (e + 1) v = true :: route e (U v) := by
        show (if cand e (U v) = true then _ else _) = _; rw [if_neg hc]
      rw [hr, ups_cons_true, ih]

theorem downs_replicate_true (n : Nat) : downs (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => show 0 + downs (List.replicate k true) = 0; rw [ih]

theorem downs_replicate_false (n : Nat) : downs (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ k ih => show 1 + downs (List.replicate k false) = k + 1; rw [ih]; omega

theorem route_split (e p : Nat) :
    (route e p = List.replicate e true ∧ ∀ i, i < e → cand (e - i - 1) (iterU (i + 1) p) = false) ∨
    (∃ k e', e = k + 1 + e' ∧ (∀ i, i < k → cand (e - i - 1) (iterU (i + 1) p) = false) ∧
      cand e' (U (iterU k p)) = true ∧
      route e p = List.replicate k true ++ (List.replicate (bdet (U (iterU k p))) false ++
        true :: route e' (U (drun (bdet (U (iterU k p))) (iterU k p))))) := by
  induction e generalizing p with
  | zero => left; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ e ih =>
    by_cases hc : cand e (U p) = true
    · right
      refine ⟨0, e, by omega, fun i hi => absurd hi (Nat.not_lt_zero _), hc, ?_⟩
      show (if cand e (U p) = true then _ else _) = _
      rw [if_pos hc]; rfl
    · have hc' : cand e (U p) = false := by
        cases h : cand e (U p)
        · rfl
        · exact absurd h hc
      have hr : route (e + 1) p = true :: route e (U p) := by
        show (if cand e (U p) = true then _ else _) = _; rw [if_neg hc]
      rcases ih (U p) with ⟨h1, h2⟩ | ⟨k, e', h0, h1, h2, h3⟩
      · left
        refine ⟨by rw [hr, h1]; rfl, ?_⟩
        intro i hi
        rcases i with _ | i
        · exact hc'
        · have := h2 i (by omega)
          have e1 : e + 1 - (i + 1) - 1 = e - i - 1 := by omega
          rw [e1]; exact this
      · right
        refine ⟨k + 1, e', by omega, ?_, h2, ?_⟩
        · intro i hi
          rcases i with _ | i
          · have e1 : e + 1 - 0 - 1 = e := by omega
            rw [e1]; exact hc'
          · have := h1 i (by omega)
            have e1 : e + 1 - (i + 1) - 1 = e - i - 1 := by omega
            rw [e1]; exact this
        · rw [hr, h3]; rfl

/-! ## safety of every vertex of a walk -/

/-- every vertex of the walk except the end is safe for its suffix -/
def SafeAll : Nat → List Bool → Prop
  | _, [] => True
  | q, s :: ω => Safe q (s :: ω) ∧ SafeAll (step s q) ω

theorem SafeAll_upRun (K q : Nat) (ρ : List Bool)
    (h : ∀ i, i < K → Safe (iterU i q) (List.replicate (K - i) true ++ ρ))
    (h2 : SafeAll (iterU K q) ρ) : SafeAll q (List.replicate K true ++ ρ) := by
  induction K generalizing q with
  | zero => exact h2
  | succ K ih =>
    show Safe q (true :: (List.replicate K true ++ ρ)) ∧ SafeAll (U q) (List.replicate K true ++ ρ)
    refine ⟨?_, ih (U q) (fun i hi => ?_) h2⟩
    · have := h 0 (by omega)
      rw [Nat.sub_zero] at this; exact this
    · have := h (i + 1) (by omega)
      have e : K + 1 - (i + 1) = K - i := by omega
      rw [e] at this; exact this

theorem SafeAll_downRun (b v : Nat) (ρ : List Bool)
    (h : ∀ t, t < b → Safe (drun t v) (List.replicate (b - t) false ++ ρ))
    (h2 : SafeAll (drun b v) ρ) : SafeAll v (List.replicate b false ++ ρ) := by
  induction b generalizing v with
  | zero => exact h2
  | succ b ih =>
    show Safe v (false :: (List.replicate b false ++ ρ)) ∧ SafeAll (D v) (List.replicate b false ++ ρ)
    refine ⟨?_, ih (D v) (fun t ht => ?_) h2⟩
    · have := h 0 (by omega)
      rw [Nat.sub_zero] at this; exact this
    · have := h (t + 1) (by omega)
      have e : b + 1 - (t + 1) = b - t := by omega
      rw [e] at this; exact this

theorem safe_of_SafeAll (q : Nat) (ω : List Bool) (h : SafeAll q ω) :
    ∀ a ∈ (verts ω q).dropLast, ∀ τ, drun τ (walk ω q) ≠ a := by
  induction ω generalizing q with
  | nil => intro a ha; simp [verts] at ha
  | cons s ω ih =>
    intro a ha τ
    obtain ⟨h1, h2⟩ := h
    have hv : verts (s :: ω) q = q :: verts ω (step s q) := rfl
    rw [hv, List.dropLast_cons_of_ne_nil (verts_ne_nil _ _)] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1 τ
    · exact ih (step s q) h2 a ha τ

/-! ## Lemma S above a detour bottom -/

theorem no_loop (h512 : T512Int) (b z c : Nat) (ss : List Bool) (hz : 128 * (5 * b + 3) ^ 6 + 2 ≤ z)
    (hn1 : 1 ≤ ss.length) (hn : ss.length ≤ 5 * b + 3) (hc : z ≤ c) (hg : allGe z ss c)
    (hw : walk ss c = c) : False := by
  have ht6 : 5 * b + 3 ≤ (5 * b + 3) ^ 6 := by
    have : (5 * b + 3) ^ 1 ≤ (5 * b + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa using this
  have hS := lemmaS h512 ss c z hn1 (by omega) (by omega) hg hw
  have hu := ups_le_length ss
  have h1 : (ups ss + ss.length) ^ 5 ≤ (2 * (5 * b + 3)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 4 * ss.length * (ups ss + ss.length) ^ 5 ≤ 4 * (5 * b + 3) * (2 * (5 * b + 3)) ^ 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) h1
  have e : 4 * (5 * b + 3) * (2 * (5 * b + 3)) ^ 5 = 128 * (5 * b + 3) ^ 6 := by
    generalize 5 * b + 3 = t
    rw [Nat.mul_pow, show t ^ 6 = t ^ 5 * t from Nat.pow_succ _ _]
    generalize t ^ 5 = X
    calc 4 * t * (2 ^ 5 * X) = (4 * 2 ^ 5) * (X * t) := by ac_rfl
      _ = 128 * (X * t) := rfl
  omega

/-! ## one detour block: distinct vertices -/

theorem upRun_height (K z c v : Nat) (b : Nat) (hc : z ≤ c) (hz : 1 ≤ z) (hv : iterU K c = v)
    (hvz : v ≤ z * 2 ^ b) : K ≤ 2 * b + 1 := by
  have h1 := iterU_lower K c
  rw [hv] at h1
  apply le_of_pow3
  have h2 : 3 ^ K * z ≤ 2 ^ (K + b) * z := by
    calc 3 ^ K * z ≤ 3 ^ K * c := Nat.mul_le_mul_left _ hc
      _ ≤ 2 ^ K * v := h1
      _ ≤ 2 ^ K * (z * 2 ^ b) := Nat.mul_le_mul_left _ hvz
      _ = 2 ^ (K + b) * z := by rw [Nat.pow_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_right h2 hz

theorem combine (h512 : T512Int) (q K b : Nat) (ω' : List Bool) (hq : 1 ≤ q)
    (hz : 128 * (5 * b + 3) ^ 6 + 2 ≤ drun b (iterU K q))
    (hND : (verts ω' (U (drun b (iterU K q)))).Nodup)
    (hO4 : ∀ a ∈ verts ω' (U (drun b (iterU K q))),
      (∃ i, a = iterU i (U (drun b (iterU K q)))) ∨ U (iterU K q) < a) :
    (verts (List.replicate K true ++ (List.replicate b false ++ true :: ω')) q).Nodup ∧
    ∀ a ∈ verts (List.replicate K true ++ (List.replicate b false ++ true :: ω')) q,
      (∃ i, i < K ∧ a = iterU i q) ∨ drun b (iterU K q) ≤ a := by
  have hverts : verts (List.replicate K true ++ (List.replicate b false ++ true :: ω')) q =
      (verts (List.replicate K true) q).dropLast ++ ((verts (List.replicate b false) (iterU K q)).dropLast ++
        (drun b (iterU K q) :: verts ω' (U (drun b (iterU K q))))) := by
    rw [verts_append, walk_replicate_true, verts_append]; rfl
  rw [hverts]
  generalize hv : iterU K q = v at *
  generalize hzd : drun b v = z at *
  have hz2 : 2 ≤ z := by omega
  have hvz : v ≤ z * 2 ^ b := ((drun_eq_iff b v z (by omega)).1 hzd).2
  have hzv : z ≤ v := by rw [← hzd]; exact drun_anti 0 b v (by omega)
  have hzU : z < U z := lt_U z (by omega)
  have hvU : v < U v := lt_U v (by omega)
  have hdz : ∀ t, t ≤ b → z ≤ drun t v := fun t ht => by rw [← hzd]; exact drun_anti t b v ht
  have hdv : ∀ t, drun t v ≤ v := fun t => drun_anti 0 t v (by omega)
  -- the first ray of ω' stays at most 2b+1 steps below v
  have hi_bound : ∀ i c, c = iterU i (U z) → c ≤ v → i ≤ 2 * b + 1 := by
    intro i c hc hcv
    have h1 := iterU_lower i (U z)
    rw [← hc] at h1
    apply le_of_pow3
    have h2 : 3 ^ i * U z ≤ 2 ^ (i + b) * U z := by
      calc 3 ^ i * U z ≤ 2 ^ i * c := h1
        _ ≤ 2 ^ i * (z * 2 ^ b) := Nat.mul_le_mul_left _ (Nat.le_trans hcv hvz)
        _ ≤ 2 ^ i * (U z * 2 ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hzU))
        _ = 2 ^ (i + b) * U z := by rw [Nat.pow_add]; ac_rfl
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have hray : ∀ i0, i0 < K → iterU (K - i0) (iterU i0 q) = v := by
    intro i0 hi0; rw [← iterU_add, Nat.add_sub_cancel' (Nat.le_of_lt hi0), hv]
  -- closed walk (A): ray vertex = down-run vertex
  have loopA : ∀ i0 t, i0 < K → t ≤ b → iterU i0 q = drun t v → False := by
    intro i0 t hi0 ht he
    have hc : z ≤ iterU i0 q := by rw [he]; exact hdz t ht
    have hK := upRun_height (K - i0) z (iterU i0 q) v b hc (by omega) (hray i0 hi0) hvz
    apply no_loop h512 b z (iterU i0 q) (List.replicate (K - i0) true ++ List.replicate t false) hz
    · simp; omega
    · simp; omega
    · exact hc
    · rw [allGe_append, walk_replicate_true, hray i0 hi0]
      exact ⟨allGe_upRun z _ _ hc (by omega), allGe_downRun z t v (fun t' ht' => hdz t' (by omega))⟩
    · rw [walk_append, walk_replicate_true, hray i0 hi0]; exact he.symm
  -- closed walk (B): ray vertex = vertex of the first ray of ω'
  have loopB : ∀ i0 i, i0 < K → iterU i0 q = iterU i (U z) → False := by
    intro i0 i hi0 he
    have hc : z ≤ iterU i0 q := by rw [he]; exact Nat.le_trans (Nat.le_of_lt hzU) (iterU_ge _ _ (by omega))
    have hK := upRun_height (K - i0) z (iterU i0 q) v b hc (by omega) (hray i0 hi0) hvz
    have hcv : iterU i0 q ≤ v := by rw [← hv]; exact iterU_mono _ _ _ hq (Nat.le_of_lt hi0)
    have hi := hi_bound i _ he hcv
    apply no_loop h512 b z (iterU i0 q)
      (List.replicate (K - i0) true ++ (List.replicate b false ++ (true :: List.replicate i true))) hz
    · simp; omega
    · simp; omega
    · exact hc
    · rw [allGe_append, walk_replicate_true, hray i0 hi0, allGe_append]
      refine ⟨allGe_upRun z _ _ hc (by omega), allGe_downRun z b v (fun t' ht' => hdz t' (by omega)), ?_⟩
      show z ≤ drun b v ∧ allGe z (List.replicate i true) (U (drun b v))
      rw [hzd]; exact ⟨Nat.le_refl _, allGe_upRun z _ _ (Nat.le_of_lt hzU) (by omega)⟩
    · rw [walk_append, walk_replicate_true, hray i0 hi0, walk_append]
      show walk (List.replicate i true) (U (drun b v)) = iterU i0 q
      rw [hzd, walk_replicate_true]; exact he.symm
  -- closed walk (C): down-run vertex = vertex of the first ray of ω'
  have loopC : ∀ t i, t ≤ b → drun t v = iterU i (U z) → False := by
    intro t i ht he
    have hc : z ≤ drun t v := hdz t ht
    have hi := hi_bound i _ he (hdv t)
    have hw1 : drun (b - t) (drun t v) = z := by rw [← drun_add, Nat.add_sub_cancel' ht, hzd]
    apply no_loop h512 b z (drun t v) (List.replicate (b - t) false ++ (true :: List.replicate i true)) hz
    · simp; omega
    · simp; omega
    · exact hc
    · rw [allGe_append]
      refine ⟨allGe_downRun z _ _ (fun t' ht' => ?_), ?_⟩
      · rw [← drun_add]; exact hdz _ (by omega)
      · show z ≤ walk (List.replicate (b - t) false) (drun t v) ∧
          allGe z (List.replicate i true) (U (walk (List.replicate (b - t) false) (drun t v)))
        have : walk (List.replicate (b - t) false) (drun t v) = z := hw1
        rw [this]; exact ⟨Nat.le_refl _, allGe_upRun z _ _ (Nat.le_of_lt hzU) (by omega)⟩
    · rw [walk_append]
      show walk (List.replicate i true) (U (walk (List.replicate (b - t) false) (drun t v))) = drun t v
      have : walk (List.replicate (b - t) false) (drun t v) = z := hw1
      rw [this, walk_replicate_true]; exact he.symm
  constructor
  · rw [List.nodup_append, List.nodup_append, List.nodup_cons]
    refine ⟨nodup_upList K q hq, ⟨nodup_drunList b v (by omega), ⟨?_, hND⟩, ?_⟩, ?_⟩
    · intro hm
      rcases hO4 z hm with ⟨i, hi⟩ | h
      · have := iterU_ge i (U z) (by omega); omega
      · omega
    · intro a ha c hc
      obtain ⟨t, ht, rfl⟩ := (mem_drunList b v a).1 ha
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [← hzd]; exact Nat.ne_of_gt (drun_strict t b v ht (by omega))
      · intro he
        rcases hO4 c hc with ⟨i, hi⟩ | h
        · exact loopC t i (by omega) (he.trans hi)
        · have := hdv t; omega
    · intro a ha c hc he
      obtain ⟨i0, hi0, rfl⟩ := (mem_upList K q a).1 ha
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨t, ht, rfl⟩ := (mem_drunList b v c).1 hc
        exact loopA i0 t hi0 (by omega) he
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact loopA i0 b hi0 (Nat.le_refl _) (he.trans hzd.symm)
        · rcases hO4 c hc with ⟨i, hi⟩ | h
          · exact loopB i0 i hi0 (he.trans hi)
          · have : iterU i0 q ≤ v := by rw [← hv]; exact iterU_mono _ _ _ hq (Nat.le_of_lt hi0)
            omega
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := (mem_upList K q a).1 ha
      exact Or.inl ⟨i, hi, rfl⟩
    · right
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨t, ht, rfl⟩ := (mem_drunList b v a).1 ha
        exact hdz t (by omega)
      · rcases List.mem_cons.1 ha with rfl | ha
        · exact Nat.le_refl _
        · rcases hO4 a ha with ⟨i, rfl⟩ | h
          · exact Nat.le_trans (Nat.le_of_lt hzU) (iterU_ge _ _ (by omega))
          · omega

/-! ## one detour block: safety -/

/-- the carry at the detour start `v`: `carry v (D^b U ω') ≤ 2^(b+2)·3^(e'+1)` when `γ ≤ 2` at the top -/
theorem carry_v_bound (v b e' : Nat) (ω' : List Bool) (hω : ups ω' = e')
    (hG : carry (U (drun b v)) ω' ≤ 2 * 3 ^ e') :
    carry v (List.replicate b false ++ true :: ω') ≤ 2 ^ (b + 2) * 3 ^ (e' + 1) := by
  have h := carry_downRun_le b v (true :: ω')
  rw [ups_cons_true, hω] at h
  have hz : carry (drun b v) (true :: ω') ≤ 5 * 3 ^ e' := by
    show (drun b v % 2) * 3 ^ ups ω' + 2 * carry (U (drun b v)) ω' ≤ 5 * 3 ^ e'
    rw [hω]
    have : drun b v % 2 * 3 ^ e' ≤ 1 * 3 ^ e' := Nat.mul_le_mul_right _ (by omega)
    omega
  have e3 : 3 ^ (e' + 1) = 3 ^ e' * 3 := Nat.pow_succ _ _
  have e4 : 2 ^ (b + 2) = 2 ^ b * 4 := by rw [Nat.pow_add]
  rw [e3] at h ⊢
  rw [e4]
  generalize 3 ^ e' = X at *
  generalize carry (drun b v) (true :: ω') = Cz at *
  generalize 2 ^ b = P at *
  have : P * (Cz + X * 3) ≤ P * 4 * (X * 3) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem combine_safe (h512 : T512Int) (q K b e' i0 : Nat) (ω' : List Bool)
    (hω : ups ω' = e') (hcand : cand e' (U (iterU K q)) = true) (hw16 : 16 ≤ U (iterU K q))
    (hbz : 10 ≤ drun b (iterU K q))
    (hG : carry (U (drun b (iterU K q))) ω' ≤ 2 * 3 ^ e')
    (hv : 2 ^ (b + 4) * (4 * (6 * b + 18) ^ 5 + 1) ≤ iterU K q)
    (htest : ∀ i, i0 ≤ i → i < K → cand (K - i + 1 + e') (iterU i q) = false)
    (h4 : ∀ i, i0 ≤ i → 4 ≤ iterU i q) :
    (∀ i, i0 ≤ i → i < K →
      Safe (iterU i q) (List.replicate (K - i) true ++ (List.replicate b false ++ true :: ω'))) ∧
    (∀ t, t ≤ b → Safe (drun t (iterU K q)) (List.replicate (b - t) false ++ true :: ω')) := by
  obtain ⟨he1, hc⟩ := cand_true e' _ hcand
  have hvpos : 1 ≤ iterU K q := by
    have : 0 < 2 ^ (b + 4) * (4 * (6 * b + 18) ^ 5 + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    omega
  have hCv := carry_v_bound (iterU K q) b e' ω' hω hG
  constructor
  · intro i hi1 hi2
    have hkw : 1 ≤ K - i := by omega
    have hrayv : iterU (K - i) (iterU i q) = iterU K q := by
      rw [← iterU_add, Nat.add_sub_cancel' (Nat.le_of_lt hi2)]
    have hw4 := h4 i hi1
    rcases Nat.lt_or_ge (3 ^ (K - i)) (2 ^ (K - i) * 2 ^ (b + 2)) with hR | hR
    · -- class R'
      apply safe_Rp h512 (K - i) b e' (U (iterU K q)) (2 ^ (b + 2)) (iterU i q) ω' hkw hω he1 hc
      · rw [hrayv]; exact lt_U _ (by omega)
      · rw [hrayv]; exact hCv
      · exact hR
      · rw [hrayv]
        have hk2 : K - i ≤ 2 * (b + 2) + 1 := by
          apply le_of_pow3; rw [Nat.pow_add]; exact Nat.le_of_lt hR
        have h5 : (3 * (K - i + 1)) ^ 5 ≤ (6 * b + 18) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        have e4 : 4 * 2 ^ (b + 2) = 2 ^ (b + 4) := by
          rw [show b + 4 = (b + 2) + 2 by omega, Nat.pow_add 2 (b + 2) 2]; omega
        rw [e4]
        calc 2 ^ (b + 4) * (4 * (3 * (K - i + 1)) ^ 5 + 1) ≤ 2 ^ (b + 4) * (4 * (6 * b + 18) ^ 5 + 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ ≤ iterU K q := hv
      · omega
    · -- class R
      have hups : ups (List.replicate (K - i) true ++ (List.replicate b false ++ true :: ω')) = K - i + 1 + e' := by
        rw [ups_append, ups_replicate_true, ups_D_U, hω]; omega
      apply safe_R (iterU i q) _ hw4 (by rw [hups]; omega)
      · rw [hups]; exact htest i hi1 hi2
      · rw [hups, carry_append, ups_D_U, hω, List.length_replicate, walk_replicate_true, hrayv]
        have hcu := carry_upRun (K - i) (iterU i q)
        generalize carry (iterU i q) (List.replicate (K - i) true) = Cw at hcu
        generalize carry (iterU K q) (List.replicate b false ++ true :: ω') = Cv at hCv
        have e2 : 3 ^ (K - i + 1 + e') = 3 ^ (K - i) * 3 ^ (e' + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [e2]
        generalize 3 ^ (e' + 1) = Q at hCv ⊢
        generalize 2 ^ (b + 2) = G at hCv hR
        generalize 2 ^ (K - i) = T2 at hcu hR ⊢
        generalize 3 ^ (K - i) = T3 at hcu hR ⊢
        have h1 : Q * Cw ≤ Q * T3 := Nat.mul_le_mul_left _ (by omega)
        have h2 : T2 * Cv ≤ T3 * Q := by
          calc T2 * Cv ≤ T2 * (G * Q) := Nat.mul_le_mul_left _ hCv
            _ = (T2 * G) * Q := by rw [Nat.mul_assoc]
            _ ≤ T3 * Q := Nat.mul_le_mul_right _ hR
        have e3 : 2 * (T3 * Q) = Q * T3 + T3 * Q := by rw [Nat.mul_comm Q T3]; omega
        rw [e3]; exact Nat.add_le_add h1 h2
  · intro t ht
    have hw : drun (b - t) (drun t (iterU K q)) = drun b (iterU K q) := by
      rw [← drun_add, Nat.add_sub_cancel' ht]
    apply safe_Dr (b - t) (drun t (iterU K q)) e' (U (iterU K q)) 2 ω' hω hc hw16
    · rw [hw]; exact hG
    · rw [hw]; omega

end Q281L
