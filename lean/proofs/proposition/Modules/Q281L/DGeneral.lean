import Q281L.DClaim
import Q281L.Mid
import Q281L.SmallData

/-!
# Q281 round 5: every `l ≥ 169` is a cycle length (given `T512Int`)

* `top_route`: the shallow ray `x → u = U^ρ x` followed by the detour route from `u` with `A` up-steps: distinct
  vertices, every deep vertex safe, the landing carry within the certificate's tolerance, few down-steps.
* `general_cycle`: the cycle `π`, `U^ρ`, `route A u`, `D^s` for a checked piece (replaces `plain_cycle`).
* `cycle_large`: every `l ≥ 524288`; `cycle_all`: every `l ≥ 169` (with `cycle_small`, `cycle_mid`).
-/

namespace Q281L

open Q281Gaps

theorem top_route (h512 : T512Int) (x ρ A : Nat) (hx : 1 ≤ x) (hu : 2 ^ 101 ≤ U (iterU ρ x)) :
    (verts (List.replicate ρ true ++ route A (iterU ρ x)) x).Nodup ∧
    (∀ a ∈ (verts (List.replicate ρ true ++ route A (iterU ρ x)) x).dropLast,
      (∃ i, i ≤ ρ ∧ a = iterU i x) ∨ ∀ τ, drun τ (walk (List.replicate ρ true ++ route A (iterU ρ x)) x) ≠ a) ∧
    (∀ a ∈ verts (List.replicate ρ true ++ route A (iterU ρ x)) x, (∃ i, i ≤ ρ ∧ a = iterU i x) ∨ 2 ^ 14 ≤ a) ∧
    carry (iterU ρ x) (route A (iterU ρ x)) * 2 ^ 45 ≤ 3 ^ A * (iterU ρ x + 2 ^ 46) ∧
    downs (route A (iterU ρ x)) ≤ 11 + 5 * blen A := by
  have hdeep : ∀ i, ρ + 1 ≤ i → 2 ^ 101 ≤ iterU i x := by
    intro i hi
    have : iterU (ρ + 1) x ≤ iterU i x := iterU_mono _ _ _ hx hi
    rw [iterU_succ'] at this; omega
  generalize hud : iterU ρ x = u at *
  have hu1 : 1 ≤ u := by rw [← hud]; exact Nat.le_trans hx (iterU_ge _ _ hx)
  rcases route_split A u with ⟨hr, htest⟩ | ⟨k, e', hA, htest, hc', hr⟩
  · -- no detour at all
    rw [hr, List.replicate_append_replicate]
    have hwalk : walk (List.replicate (ρ + A) true) x = iterU (ρ + A) x := walk_replicate_true _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [verts_replicate_true]
      exact nodup_map_range _ _ (fun i j hij _ => Nat.ne_of_lt (iterU_lt i j x hx hij))
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := (mem_upList _ x a).1 ha
      rcases Nat.lt_or_ge ρ i with h | h
      · right
        obtain ⟨i', rfl⟩ : ∃ i', i = ρ + (i' + 1) := ⟨i - ρ - 1, by omega⟩
        have hiu : iterU (ρ + (i' + 1)) x = iterU (i' + 1) u := by rw [iterU_add, hud]
        have hw : walk (List.replicate (A - (i' + 1)) true) (iterU (ρ + (i' + 1)) x) = iterU (ρ + A) x := by
          rw [walk_replicate_true, ← iterU_add]; congr 1; omega
        have hu' : ups (List.replicate (A - (i' + 1)) true) = A - (i' + 1) := ups_replicate_true _
        have hS : Safe (iterU (ρ + (i' + 1)) x) (List.replicate (A - (i' + 1)) true) := by
          apply safe_R _ _ (Nat.le_trans (by decide) (hdeep _ (by omega))) (by rw [hu']; omega)
          · rw [hu', hiu]
            have := htest i' (by omega)
            rw [show A - i' - 1 = A - (i' + 1) by omega] at this; exact this
          · rw [hu']; exact carry_upRun_le2 _ _
        intro τ
        have := hS τ
        rw [hw] at this; rw [hwalk]; exact this
      · exact Or.inl ⟨i, h, rfl⟩
    · intro a ha
      rw [verts_replicate_true] at ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      rcases Nat.lt_or_ge ρ i with h | h
      · right; exact Nat.le_trans (by decide) (hdeep i (by omega))
      · exact Or.inl ⟨i, h, rfl⟩
    · have h1 := carry_upRun A u
      have h2 : carry u (List.replicate A true) ≤ 3 ^ A := Nat.le_trans (Nat.le_add_right _ _) h1
      calc carry u (List.replicate A true) * 2 ^ 45 ≤ 3 ^ A * 2 ^ 45 := Nat.mul_le_mul_right _ h2
        _ ≤ 3 ^ A * (u + 2 ^ 46) := Nat.mul_le_mul_left _ (by
            have : 2 ^ 45 ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by decide)
            omega)
    · rw [downs_replicate_true]; omega
  · -- the first detour at v = U^k u
    obtain ⟨v, hvd⟩ : ∃ v, iterU k u = v := ⟨_, rfl⟩
    have hvx : iterU (ρ + k) x = v := by rw [iterU_add, hud, hvd]
    have hc'v : cand e' (U v) = true := by rw [← hvd]; exact hc'
    have hw101 : 2 ^ 101 ≤ U v := by
      have : iterU 1 u ≤ iterU (k + 1) u := iterU_mono _ _ _ hu1 (by omega)
      rw [iterU_succ' k u, hvd] at this
      exact Nat.le_trans hu this
    obtain ⟨L', hL'def⟩ : ∃ L', blen (U v) = L' := ⟨_, rfl⟩
    have hL' : 102 ≤ L' := by have := blen_gt (U v) 101 hw101; omega
    have hw'lt : U v < 2 ^ L' := hL'def ▸ blen_lt (U v)
    have hw'ge : 2 ^ (L' - 1) ≤ U v := hL'def ▸ pow_blen_le (U v) (by omega)
    have hb'1 : 3 * L' + 31 ≤ 8 * bL L' := by unfold bL; omega
    have hb'2 : 8 * bL L' ≤ 3 * L' + 38 := by unfold bL; omega
    obtain ⟨hv', hz'⟩ := detour_bottom v L' hL' hw'ge
    have hb' : bdet (U v) = bL L' := by rw [bdet_eq, hL'def]
    have IHc := claim h512 e' v hc'v hw101
    rw [hvd, hb'] at hr
    rw [hb'] at IHc
    obtain ⟨hND, hSA, hCp, hO4, hdn⟩ := IHc
    have hzz : 128 * (5 * bL L' + 3) ^ 6 + 2 ≤ drun (bL L') v := Nat.le_trans (master2 L' hL') hz'
    have hvv : 2 ^ (bL L' + 4) * (4 * (6 * bL L' + 18) ^ 5 + 1) ≤ v := Nat.le_trans (master1 L' hL') hv'
    have hz10 : 10 ≤ drun (bL L') v := by
      have : 1 ≤ (5 * bL L' + 3) ^ 6 := Nat.one_le_pow _ _ (by omega)
      omega
    have hz14 : 2 ^ 14 ≤ drun (bL L') v := by
      have : 2 ^ 14 ≤ 2 ^ (L' - 2 - bL L') := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    generalize hω' : route e' (U (drun (bL L') v)) = ω' at *
    have hσ : List.replicate ρ true ++ route A u =
        List.replicate (ρ + k) true ++ (List.replicate (bL L') false ++ true :: ω') := by
      rw [hr, ← List.append_assoc, List.replicate_append_replicate]
    have hcomb := combine h512 x (ρ + k) (bL L') ω' hx (by rw [hvx]; exact hzz) (by rw [hvx]; exact hND)
      (by rw [hvx]; exact hO4)
    rw [hvx] at hcomb
    have hups' : ups ω' = e' := by rw [← hω']; exact ups_route _ _
    have hsafe := combine_safe h512 x (ρ + k) (bL L') e' (ρ + 1) ω' hups'
      (by rw [hvx]; exact hc'v) (by rw [hvx]; omega) (by rw [hvx]; exact hz10) (by rw [hvx]; exact hCp)
      (by rw [hvx]; exact hvv)
      (by
        intro i hi1 hi2
        have := htest (i - ρ - 1) (by omega)
        rw [show i - ρ - 1 + 1 = i - ρ by omega, ← hud, ← iterU_add, Nat.add_sub_cancel' (by omega : ρ ≤ i),
          show A - (i - ρ - 1) - 1 = ρ + k - i + 1 + e' by omega] at this
        exact this)
      (fun i hi => Nat.le_trans (by decide) (hdeep i hi))
    rw [hvx] at hsafe
    obtain ⟨hsR, hsD⟩ := hsafe
    have hrest : walk (List.replicate (ρ + k) true ++ (List.replicate (bL L') false ++ true :: ω')) x =
        walk (List.replicate (bL L') false ++ true :: ω') v := by
      rw [walk_append, walk_replicate_true, hvx]
    have hSAv : SafeAll v (List.replicate (bL L') false ++ true :: ω') := by
      apply SafeAll_downRun
      · intro t ht; exact hsD t (Nat.le_of_lt ht)
      · refine ⟨?_, hSA⟩
        have := hsD (bL L') (Nat.le_refl _)
        rw [Nat.sub_self] at this; exact this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hσ]; exact hcomb.1
    · rw [hσ, hrest, verts_append, walk_replicate_true, hvx,
        List.dropLast_append_of_ne_nil (verts_ne_nil _ _)]
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := (mem_upList _ x a).1 ha
        rcases Nat.lt_or_ge ρ i with h | h
        · right
          have hS := hsR i (by omega) hi
          intro τ
          have := hS τ
          rw [walk_append, walk_replicate_true, ← iterU_add, Nat.add_sub_cancel' (Nat.le_of_lt hi), hvx] at this
          exact this
        · exact Or.inl ⟨i, h, rfl⟩
      · right; exact safe_of_SafeAll v _ hSAv a ha
    · intro a ha
      rw [hσ] at ha
      rcases hcomb.2 a ha with ⟨i, hi, rfl⟩ | h
      · rcases Nat.lt_or_ge ρ i with h | h
        · right; exact Nat.le_trans (by decide) (hdeep i (by omega))
        · exact Or.inl ⟨i, h, rfl⟩
      · right; omega
    · -- the landing carry
      have hCv := carry_v_bound v (bL L') e' ω' hups' hCp
      rw [hr, carry_append, ups_D_U, hups', List.length_replicate, walk_replicate_true, hvd]
      have hcu := carry_upRun k u
      have hup := iterU_upper k u
      rw [hvd] at hup
      have hb47 : 2 ^ (bL L' + 47) ≤ v := by
        have : 2 ^ (bL L' + 47) ≤ 2 ^ (L' - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      generalize carry u (List.replicate k true) = Cu at hcu
      generalize carry v (List.replicate (bL L') false ++ true :: ω') = Cv at hCv
      have e2 : 3 ^ A = 3 ^ k * 3 ^ (e' + 1) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e2]
      have e3 : 2 ^ (bL L' + 47) = 2 ^ (bL L' + 2) * 2 ^ 45 := by rw [← Nat.pow_add]
      rw [e3] at hb47
      generalize 3 ^ (e' + 1) = Q at hCv ⊢
      generalize 2 ^ (bL L' + 2) = G at hCv hb47
      generalize 2 ^ k = T2 at hcu hup ⊢
      generalize 3 ^ k = T3 at hcu hup ⊢
      have h46 : (2 : Nat) ^ 46 = 2 * 2 ^ 45 := rfl
      rw [h46]
      have hE : 1 ≤ 2 ^ 45 := Nat.one_le_two_pow
      generalize 2 ^ 45 = E at hb47 hE ⊢
      -- (Q·Cu + T2·Cv)·E ≤ T3·Q·(u + 2E)
      have hTG : T2 * (G * E) ≤ T3 * (u + 1) := by
        calc T2 * (G * E) ≤ T2 * v := Nat.mul_le_mul_left _ hb47
          _ ≤ T2 * v + T2 := Nat.le_add_right _ _
          _ ≤ T3 * (u + 1) := hup
      have hCu : Cu ≤ T3 := Nat.le_trans (Nat.le_add_right _ _) hcu
      have h1 : Q * Cu * E ≤ (T3 * Q) * E := by
        apply Nat.mul_le_mul_right
        calc Q * Cu ≤ Q * T3 := Nat.mul_le_mul_left _ hCu
          _ = T3 * Q := Nat.mul_comm _ _
      have h2 : T2 * Cv * E ≤ (T3 * Q) * (u + 1) := by
        calc T2 * Cv * E ≤ T2 * (G * Q) * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCv)
          _ = (T2 * (G * E)) * Q := by ac_rfl
          _ ≤ (T3 * (u + 1)) * Q := Nat.mul_le_mul_right _ hTG
          _ = (T3 * Q) * (u + 1) := by ac_rfl
      calc (Q * Cu + T2 * Cv) * E = Q * Cu * E + T2 * Cv * E := Nat.add_mul _ _ _
        _ ≤ (T3 * Q) * E + (T3 * Q) * (u + 1) := Nat.add_le_add h1 h2
        _ = (T3 * Q) * (E + (u + 1)) := (Nat.mul_add _ _ _).symm
        _ ≤ (T3 * Q) * (u + 2 * E) := Nat.mul_le_mul_left _ (by omega)
    · rw [hr, downs_append, downs_append, downs_replicate_true, downs_replicate_false]
      show 0 + (bL L' + (0 + downs ω')) ≤ 11 + 5 * blen A
      have : blen e' ≤ blen A := blen_mono e' A (by obtain ⟨h, _⟩ := cand_true e' _ hc'v; exact h) (by omega)
      rw [hL'def] at hdn
      omega

/-- the cycle of a checked piece: template path, shallow ray, detour route, final down-run -/
theorem general_cycle (h512 : T512Int) (pc : Piece) (hpc : pieceOK pc = true) (l a0 : Nat)
    (hR1 : pc.lo * 3 ^ a0 ≤ 2 ^ PREC * 2 ^ l) (hR2 : 2 ^ PREC * 2 ^ l < pc.hi * 3 ^ a0)
    (hA : pc.j + ups (pword pc.t.m pc.t.w) + pc.t.rho + 1 ≤ a0)
    (hs : a0 + pc.t.m + 12 + 5 * blen l ≤ l + pc.j + ups (pword pc.t.m pc.t.w)) : ∃ c, IsCycle c l := by
  obtain ⟨ht, _, _, _, _, hray, _, _, _⟩ := pieceOK_parts pc hpc
  obtain ⟨hy, hπ, hP14, hPnd, hule, hUu, hraymask⟩ := tmplOK_parts pc.t ht
  generalize hπdef : pword pc.t.m pc.t.w = π at *
  generalize hAP : ups π = aP at *
  obtain ⟨A, hAdef⟩ : ∃ A, a0 = pc.j + aP + pc.t.rho + A := ⟨a0 - (pc.j + aP + pc.t.rho), by omega⟩
  have hx : 1 ≤ pc.t.x := by
    rcases Nat.eq_zero_or_pos pc.t.x with h0 | h0
    · exfalso
      have : ∀ n, iterU n 0 = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ k ih => show iterU k (U 0) = 0; exact ih
      rw [h0, this] at hUu; simp [U] at hUu
    · exact h0
  have hK0 : 2 ^ 101 ≤ U (iterU pc.t.rho pc.t.x) := by
    have : 2 * 2 ^ K0 ≤ pc.t.y * 2 ^ K0 := Nat.mul_le_mul_right _ hy
    have e : 2 ^ 101 = 2 * 2 ^ K0 := by rfl
    omega
  obtain ⟨hND, hSafe, hHigh, hCar, hDn⟩ := top_route h512 pc.t.x pc.t.rho A hx hK0
  generalize hud : iterU pc.t.rho pc.t.x = u at *
  generalize hωd : route A u = ω at *
  have hupsω : ups ω = A := by rw [← hωd]; exact ups_route _ _
  have hlenω : ω.length = A + downs ω := by rw [← ups_add_downs, hupsω]
  have hAl : A ≤ l := by omega
  have hbl : blen A ≤ blen l := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0]; unfold blen; simp
    · exact blen_mono A l h0 hAl
  obtain ⟨s, hsdef⟩ : ∃ s, l = pc.t.m + pc.t.rho + ω.length + s :=
    ⟨l - (pc.t.m + pc.t.rho + ω.length), by omega⟩
  have hs1 : 1 ≤ s := by omega
  let σ := List.replicate pc.t.rho true ++ ω
  have hσx : walk σ pc.t.x = walk ω u := by
    show walk (List.replicate pc.t.rho true ++ ω) pc.t.x = _
    rw [walk_append, walk_replicate_true, hud]
  generalize hTd : walk ω u = T at hσx
  -- landing
  have hT2 : 2 ^ ω.length * T = 3 ^ A * u + carry u ω := by
    rw [← hTd, carry_id, hupsω]
  have hpcl := piece_landing pc hpc ω.length A s (carry u ω) T l a0 (by rw [hud]; exact hT2)
    (by rw [hud]; exact hCar) hsdef (by rw [hπdef, hAP]; exact hAdef) hR1 hR2
  obtain ⟨hl1, hl2⟩ := hpcl
  have hland : drun s T = pc.t.y := piece_lands pc hpc s T hl1 hl2
  have hlen : π.length + σ.length + s = l := by
    rw [← hπdef, pword_length]; simp [σ]; omega
  rw [← hlen]
  have hπnd : (verts π pc.t.y).Nodup := (nodupM_sound _ 0 hPnd).1
  apply cycle_of_parts pc.t.y pc.t.x π σ s hπ hs1 hy (by rw [hσx]; exact hland)
  · exact hπnd.sublist (List.dropLast_sublist _)
  · exact hND.sublist (List.dropLast_sublist _)
  · -- path vs σ
    intro a ha b hb
    have haP : a ∈ verts π pc.t.y := mem_of_mem_dropLast' ha
    have ha14 : a < 2 ^ 14 := by
      have := List.all_eq_true.1 hP14 a haP; simpa using this
    rcases hHigh b (mem_of_mem_dropLast' hb) with ⟨i, hi, rfl⟩ | h
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [iterU_zero, ← hπ]; exact ne_last_of_nodup π pc.t.y a hπnd ha
      · have hmem := iterU_mem_rayV pc.t.rho pc.t.x i h0 hi
        have hm := List.all_eq_true.1 hraymask _ hmem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
        rcases hm with hb14 | hmask
        · omega
        · have := not_mem_of_mask _ _ hmask
          intro e; subst e; exact this haP
    · omega
  · -- path vs down-run
    intro a ha τ hτ
    rw [hσx]
    exact path_vertex_avoids pc hpc s T a τ hl1 hl2 (by rw [hπdef]; exact mem_of_mem_dropLast' ha) hτ
  · -- σ vs down-run
    intro a ha τ hτ
    rcases hSafe a ha with ⟨i, hi, rfl⟩ | h
    · rw [hσx]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [iterU_zero]
        exact path_vertex_avoids pc hpc s T _ τ hl1 hl2 (by rw [hπdef, ← hπ]; exact walk_mem_verts _ _) hτ
      · have hmem := iterU_mem_rayV pc.t.rho pc.t.x i h0 hi
        have hw := List.all_eq_true.1 hray _ hmem
        have hpos : 1 ≤ iterU i pc.t.x := Nat.le_trans hx (iterU_ge _ _ hx)
        exact fun h => piece_avoids_v pc hpc s T _ τ hl1 hl2 hpos hw (by omega) h.symm
    · exact fun e => h τ e.symm

/-- every length `l ≥ 524288` is a cycle length -/
theorem cycle_large (h512 : T512Int) (l : Nat) (hl : 524288 ≤ l) : ∃ c, IsCycle c l := by
  obtain ⟨a0, ha1, ha2⟩ := exists_log3 (2 ^ l) (Nat.one_le_two_pow)
  obtain ⟨pc, hmem, hR1, hR2⟩ := chain_cover chain chain_ok l a0 ha1 ha2
  have hpc := List.all_eq_true.1 chain_all_ok pc hmem
  have hside := List.all_eq_true.1 side_ok pc hmem
  simp only [sideOK, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨hs1, hs2⟩ := hside
  obtain ⟨aP, hAP⟩ : ∃ aP, ups (pword pc.t.m pc.t.w) = aP := ⟨_, rfl⟩
  rw [hAP] at hs1 hs2
  have h2L : 2 ^ 726 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (by omega)
  apply general_cycle h512 pc hpc l a0 hR1 hR2
  · rw [hAP]
    rcases Nat.lt_or_ge a0 (pc.j + aP + pc.t.rho + 1) with h | h
    · exfalso
      have : 3 ^ (a0 + 1) ≤ 3 ^ (pc.j + aP + pc.t.rho + 1) := Nat.pow_le_pow_right (by decide) h
      omega
    · exact h
  · rw [hAP]
    -- the template part is short: m - (j + aP) ≤ 268
    have hc : pc.t.m - (pc.j + aP) ≤ 268 := by
      rcases Nat.lt_or_ge (pc.t.m - (pc.j + aP)) 269 with h | h
      · omega
      · exfalso
        have h1 : 3 ^ 269 ≤ 3 ^ (pc.t.m - (pc.j + aP)) := Nat.pow_le_pow_right (by decide) h
        have h2 : 2 ^ 726 * 3 ^ 269 ≤ 2 ^ 726 * 3 ^ (pc.t.m - (pc.j + aP)) := Nat.mul_le_mul_left _ h1
        have h3 : 3 ^ 726 ≤ 2 ^ 726 * 3 ^ 269 := by decide +kernel
        omega
    -- a0 ≤ 2l/3
    have ha : a0 + a0 / 2 ≤ l := le_of_pow2_le _ _ (Nat.le_trans (pow3_ge a0) ha1)
    -- 855 + 15·blen l ≤ l
    have hB : 20 ≤ blen l := by
      have := blen_gt l 19 (Nat.le_trans (by decide) hl); omega
    have hm := master_len (blen l) hB
    have hlb := pow_blen_le l (by omega)
    omega

theorem pow_small (l : Nat) (h : l ≤ 524287) : 64 * l ^ 5 < 2 ^ 101 := by
  have : l ^ 5 ≤ 524287 ^ 5 := Nat.pow_le_pow_left h 5
  have : 64 * 524287 ^ 5 < 2 ^ 101 := by decide +kernel
  omega

/-- **every `l ≥ 169` is the length of a simple cycle** (given `T512Int`) -/
theorem cycle_all (h512 : T512Int) (l : Nat) (hl : 169 ≤ l) : ∃ c, IsCycle c l := by
  rcases Nat.lt_or_ge l 726 with h1 | h1
  · exact cycle_small h512 l hl (by omega)
  · rcases Nat.lt_or_ge l 524288 with h2 | h2
    · exact cycle_mid h512 l h1 (pow_small l (by omega))
    · exact cycle_large h512 l h2

end Q281L
