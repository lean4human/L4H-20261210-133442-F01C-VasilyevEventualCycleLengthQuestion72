import Q281L.Plain
import Q281L.Mid

/-!
# Q281 round 5: a kernel checker for explicit plain cycles (used for `169 ≤ l ≤ 725`)

A witness `(l, y, m, w, j, a0)` names the path `π = pword m w` from `y` to `x`, the up-run `U^r` from `x` to `T`
(`r = a0 − (j + aP)`) and the down-run `D^s` from `T` back to `y` (`s = l − (m + r)`).  `smallOK` checks, with
bit masks and Boolean list tests, everything `cycle_of_parts` needs, except that up-run vertices `≥ 128·l^6` are
kept off the down-run by Lemma S (`upDown_no_meet`) rather than by computation.  `small_sound` is the soundness
theorem; it takes `T512Int` as a hypothesis.
-/

namespace Q281L

open Q281Gaps

/-- membership test with the kernel-accelerated `Nat.beq` -/
def memB (v : Nat) : List Nat → Bool
  | [] => false
  | a :: t => Nat.beq a v || memB v t

theorem memB_of_mem (v : Nat) (L : List Nat) (h : v ∈ L) : memB v L = true := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    simp only [memB, Bool.or_eq_true]
    rcases List.mem_cons.1 h with h | h
    · left; subst h; simp
    · right; exact ih h

/-- an up-run vertex `w = U^i x` with `w ≥ 128·l^6` is not on the down-run from `T = U^r x` (Lemma S) -/
theorem upDown_no_meet (h512 : T512Int) (x r i τ l : Nat) (hx : 1 ≤ x) (hi : i < r) (hn : r - i + τ ≤ l)
    (hB : 128 * l ^ 6 ≤ iterU i x) (h4 : 4 * l ≤ iterU i x) (he : drun τ (iterU r x) = iterU i x) : False := by
  generalize hw : iterU i x = w at hB h4 he
  have hw1 : 1 ≤ w := by rw [← hw]; exact Nat.le_trans hx (iterU_ge _ _ hx)
  have hTw : iterU (r - i) w = iterU r x := by
    rw [← hw, ← iterU_add]; congr 1; omega
  let ss := List.replicate (r - i) true ++ List.replicate τ false
  have hclosed : walk ss w = w := by
    show walk (List.replicate (r - i) true ++ List.replicate τ false) w = w
    rw [walk_append, walk_replicate_true, hTw]; exact he
  have hsslen : ss.length = r - i + τ := by simp [ss]
  have hn1 : 1 ≤ ss.length := by rw [hsslen]; omega
  have hg : allGe w ss w := by
    show allGe w (List.replicate (r - i) true ++ List.replicate τ false) w
    rw [allGe_append]
    refine ⟨allGe_upRun w _ w (Nat.le_refl _) hw1, ?_⟩
    rw [walk_replicate_true, hTw]
    apply allGe_downRun
    intro t ht
    rw [← he]; exact drun_anti t τ _ (by omega)
  have hS := lemmaS h512 ss w w hn1 (by omega) hw1 hg hclosed
  have hups : ups ss ≤ ss.length := ups_le_length ss
  have hb1 : (ups ss + ss.length) ^ 5 ≤ (2 * l) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hb2 : 4 * ss.length * (ups ss + ss.length) ^ 5 ≤ 4 * l * (2 * l) ^ 5 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hb1
  have hb3 : 4 * l * (2 * l) ^ 5 = 128 * l ^ 6 := by
    rw [Nat.mul_pow]; simp only [Nat.pow_succ, Nat.pow_zero]; ac_rfl
  omega

/-- duplicate-free test: vertices `< 2^14` through a bit mask, the others through a list -/
def nodupH : List Nat → Nat → List Nat → Bool
  | [], _, _ => true
  | v :: vs, acc, big =>
    if v < 2 ^ 14 then Nat.beq ((acc >>> v) % 2) 0 && nodupH vs (acc ||| (1 <<< v)) big
    else !memB v big && nodupH vs acc (v :: big)

theorem not_mem_of_memB_false (v : Nat) (L : List Nat) (h : memB v L = false) : v ∉ L := by
  intro hv; rw [memB_of_mem v L hv] at h; exact Bool.noConfusion h

theorem nodupH_sound (vs : List Nat) (acc : Nat) (big : List Nat) (h : nodupH vs acc big = true) :
    vs.Nodup ∧ (∀ v ∈ vs, v < 2 ^ 14 → acc.testBit v = false) ∧ (∀ v ∈ vs, 2 ^ 14 ≤ v → v ∉ big) := by
  induction vs generalizing acc big with
  | nil => simp
  | cons a as ih =>
    unfold nodupH at h
    by_cases ha : a < 2 ^ 14
    · rw [if_pos ha] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨ih1, ih2, ih3⟩ := ih _ _ h2
      have hbit : acc.testBit a = false := by
        have : (acc >>> a) % 2 = 0 := Nat.eq_of_beq_eq_true h1
        cases hb : acc.testBit a
        · rfl
        · have := (bit_iff acc a).2 hb; omega
      refine ⟨List.nodup_cons.2 ⟨?_, ih1⟩, ?_, ?_⟩
      · intro hm
        have := ih2 a hm ha
        simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at this
      · intro v hv hv14
        rcases List.mem_cons.1 hv with hv | hv
        · subst hv; exact hbit
        · have := ih2 v hv hv14
          simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.1
      · intro v hv hv14
        rcases List.mem_cons.1 hv with hv | hv
        · subst hv; omega
        · exact ih3 v hv hv14
    · rw [if_neg ha] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨ih1, ih2, ih3⟩ := ih _ _ h2
      refine ⟨List.nodup_cons.2 ⟨?_, ih1⟩, ?_, ?_⟩
      · intro hm
        exact ih3 a hm (by omega) (List.mem_cons_self ..)
      · intro v hv hv14
        rcases List.mem_cons.1 hv with hv | hv
        · subst hv; omega
        · exact ih2 v hv hv14
      · intro v hv hv14
        rcases List.mem_cons.1 hv with hv | hv
        · subst hv; exact not_mem_of_memB_false _ _ h1
        · intro hb; exact ih3 v hv hv14 (List.mem_cons_of_mem _ hb)

/-- `v` is not a vertex of `P`, tested through the mask of its small vertices and the list of its large ones -/
def offP (mask : Nat) (bigP : List Nat) (v : Nat) : Bool :=
  if v < 2 ^ 14 then Nat.beq ((mask >>> v) % 2) 0 else !memB v bigP

theorem offP_sound (P : List Nat) (v : Nat)
    (h : offP (maskOf (P.filter (fun z => decide (z < 2 ^ 14)))) (P.filter (fun z => decide (2 ^ 14 ≤ z))) v = true) :
    v ∉ P := by
  intro hv
  unfold offP at h
  by_cases h14 : v < 2 ^ 14
  · rw [if_pos h14] at h
    exact not_mem_of_mask _ _ h (List.mem_filter.2 ⟨hv, by simpa using h14⟩)
  · rw [if_neg h14] at h
    simp only [Bool.not_eq_true'] at h
    exact not_mem_of_memB_false _ _ h (List.mem_filter.2 ⟨hv, by simp; omega⟩)

structure SmallW where
  l : Nat
  y : Nat
  m : Nat
  w : Nat
  j : Nat
  a0 : Nat
deriving Repr

/-- the kernel check of one explicit plain cycle -/
def smallOK (d : SmallW) : Bool :=
  let π := pword d.m d.w
  let aP := ups π
  let x := walk π d.y
  let P := verts π d.y
  let r := d.a0 - (d.j + aP)
  let s := d.l - (d.m + r)
  let T := iterU r x
  let B := 128 * d.l ^ 6
  let mask := maskOf (P.filter (fun z => decide (z < 2 ^ 14)))
  let bigP := P.filter (fun z => decide (2 ^ 14 ≤ z))
  let downL := (verts (List.replicate s false) T).dropLast
  let lowD := downL.filter (fun z => decide (z < B))
  2 ≤ d.y && 1 ≤ x && d.j + aP + 1 ≤ d.a0 && d.m + r + 1 ≤ d.l && 4 * d.l ≤ B
    && Nat.beq (drun s T) d.y
    && nodupH P 0 []
    && downL.all (offP mask bigP)
    && (rayV (r - 1) x).all (fun v => offP mask bigP v && (decide (B ≤ v) || !memB v lowD))

theorem pword_len (m w : Nat) : (pword m w).length = m := by simp [pword]

theorem small_sound (h512 : T512Int) (d : SmallW) (h : smallOK d = true) : ∃ c, IsCycle c d.l := by
  unfold smallOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hy, hx⟩, hA⟩, hs⟩, h4B⟩, hland⟩, hPnd⟩, hdown⟩, hray⟩ := h
  generalize hπ : pword d.m d.w = π at *
  generalize hxdef : walk π d.y = x at *
  generalize hr : d.a0 - (d.j + ups π) = r at *
  generalize hsdef : d.l - (d.m + r) = s at *
  generalize hT : iterU r x = T at *
  have hm : π.length = d.m := by rw [← hπ]; exact pword_len _ _
  have hland' : drun s T = d.y := Nat.eq_of_beq_eq_true hland
  have hr1 : 1 ≤ r := by omega
  have hs1 : 1 ≤ s := by omega
  have hlen : π.length + (List.replicate r true).length + s = d.l := by
    rw [hm, List.length_replicate]; omega
  rw [← hlen]
  have hPnd' : (verts π d.y).Nodup := (nodupH_sound _ 0 [] hPnd).1
  have hwalk : walk (List.replicate r true) x = T := by rw [walk_replicate_true, hT]
  have hxP : x ∈ verts π d.y := by rw [← hxdef]; exact walk_mem_verts _ _
  -- every down-run vertex is off the path
  have hzP : ∀ τ, τ < s → drun τ T ∉ verts π d.y := by
    intro τ hτ hz
    exact offP_sound _ _ (List.all_eq_true.1 hdown _ ((mem_drunList s T _).2 ⟨τ, hτ, rfl⟩)) hz
  apply cycle_of_parts d.y x π (List.replicate r true) s hxdef hs1 hy (by rw [hwalk]; exact hland')
  · exact hPnd'.sublist (List.dropLast_sublist _)
  · exact nodup_upList _ _ hx
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := (mem_upList _ _ _).1 hb
    have haP : a ∈ verts π d.y := (List.dropLast_sublist _).subset ha
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      show a ≠ x
      rw [← hxdef]
      intro e
      rw [verts_concat π d.y, List.nodup_append] at hPnd'
      exact hPnd'.2.2 a ha _ (List.mem_singleton_self _) e
    · have hmem := iterU_mem_rayV (r - 1) x i h0 (by omega)
      have hm' := List.all_eq_true.1 hray _ hmem
      simp only [Bool.and_eq_true] at hm'
      intro e; subst e; exact offP_sound _ _ hm'.1 haP
  · intro a ha τ hτ e
    exact hzP τ hτ (by rw [hwalk] at e; rw [← e]; exact (List.dropLast_sublist _).subset ha)
  · intro a ha τ hτ e
    rw [hwalk] at e
    obtain ⟨i, hi, rfl⟩ := (mem_upList _ _ _).1 ha
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact hzP τ hτ (by rw [← e]; exact hxP)
    · have hmem := iterU_mem_rayV (r - 1) x i h0 (by omega)
      have hm' := List.all_eq_true.1 hray _ hmem
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm'
      by_cases hvB : 128 * d.l ^ 6 ≤ iterU i x
      · exact upDown_no_meet h512 x r i τ d.l hx hi (by omega) hvB (by omega) (by rw [hT]; exact e.symm)
      · have hnot : memB (iterU i x)
            (List.filter (fun z => decide (z < 128 * d.l ^ 6)) (verts (List.replicate s false) T).dropLast)
              = false := by
          rcases hm'.2 with h' | h'
          · exact absurd h' hvB
          · simpa using h'
        have hin : iterU i x ∈
            List.filter (fun z => decide (z < 128 * d.l ^ 6)) (verts (List.replicate s false) T).dropLast := by
          rw [List.mem_filter]
          exact ⟨(mem_drunList s T _).2 ⟨τ, hτ, e⟩, by simp; omega⟩
        rw [memB_of_mem _ _ hin] at hnot
        exact Bool.noConfusion hnot

end Q281L
