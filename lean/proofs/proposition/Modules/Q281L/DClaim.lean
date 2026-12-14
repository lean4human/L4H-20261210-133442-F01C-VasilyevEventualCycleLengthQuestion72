import Q281L.DRoute

/-!
# Q281 round 5: the main induction over detours

`claim`: let `w* = U v*` be a candidate at level `e` with `w* ≥ 2^101`, and `p = U(D^b(v*))`, `b = bdet w*`, the
top of its detour.  Then the route from `p` with `e` up-steps
* has distinct vertices,
* has every vertex safe (`SafeAll`): `p` by class P, up-run vertices by classes R/R', down-run vertices by class Dr,
* has relative carry at most 2 at `p` (`carry ≤ 2·3^e`),
* has every vertex either on the first up-run from `p` or above `w*`,
* has at most `11 + 5·blen e − blen w*` down-steps.

The proof is by strong induction on `e`.  At the next candidate `w'` (level `e' < e`) the separation of two
candidates (`cand_sep`, from T512Int) forces `k ≥ 6·blen w* + 1` up-steps before it, so `blen w' > 3·blen w*`; all the
size conditions of `combine`, `combine_safe` and class P then follow from the master inequalities.
-/

namespace Q281L

open Q281Gaps

theorem v_of_U (v L : Nat) (hL : 2 ≤ L) (h : 2 ^ (L - 1) ≤ U v) : 2 ^ (L - 2) ≤ v := by
  have e : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [show L - 1 = (L - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [e] at h
  have hp : 1 ≤ 2 ^ (L - 2) := Nat.one_le_two_pow
  unfold U at h; omega

/-- the bottom of the detour at a candidate of bit length `L ≥ 102` -/
theorem detour_bottom (v L : Nat) (hL : 102 ≤ L) (hw : 2 ^ (L - 1) ≤ U v) :
    2 ^ (L - 2) ≤ v ∧ 2 ^ (L - 2 - bL L) ≤ drun (bL L) v := by
  have hv := v_of_U v L (by omega) hw
  refine ⟨hv, ?_⟩
  have hbL : bL L ≤ L - 2 := by unfold bL; omega
  have hz1 : 1 ≤ drun (bL L) v := by
    rw [iterD_ceil]
    have h0 : 0 < 2 ^ bL L := Nat.pow_pos (by decide)
    have : 1 ≤ v := Nat.le_trans Nat.one_le_two_pow hv
    exact Nat.div_pos (by omega) h0
  have hvz := ((drun_eq_iff (bL L) v _ hz1).1 rfl).2
  have e : 2 ^ (L - 2) = 2 ^ (L - 2 - bL L) * 2 ^ bL L := by rw [← Nat.pow_add, Nat.sub_add_cancel hbL]
  rw [e] at hv
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hv hvz) (Nat.pow_pos (by decide))

theorem two_adic (p : Nat) (hp : 1 ≤ p) : ∃ ν q, q % 2 = 1 ∧ p = 2 ^ ν * q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · obtain ⟨ν, q, hq, he⟩ := ih (p / 2) (by omega) (by omega)
      refine ⟨ν + 1, q, hq, ?_⟩
      rw [Nat.pow_succ]
      have : p = 2 * (p / 2) := by omega
      rw [this, he]; ac_rfl
    · exact ⟨0, p, h, by simp⟩

/-- class P at a detour top `p = 2^ν q`, when the walk starts with at least `ν + 1` up-steps -/
theorem safe_top (ν q e wS : Nat) (ω : List Bool) (hq : q % 2 = 1) (hups : ups ω = e)
    (hpre : ∃ ρ, ω = List.replicate (ν + 1) true ++ ρ) (hcand : cand e wS = true)
    (h8 : 24 ^ 5 * (2 ^ ν * q) ^ 8 ≤ wS ^ 5) (hp4 : 4 ≤ 2 ^ ν * q)
    (hC : carry (2 ^ ν * q) ω ≤ 2 * 3 ^ e) : Safe (2 ^ ν * q) ω := by
  obtain ⟨ρ, rfl⟩ := hpre
  have he : ν + 1 + ups ρ = e := by rw [← hups, ups_append, ups_replicate_true]
  obtain ⟨_, hc⟩ := cand_true e wS hcand
  apply safe_P ν q (ν + 1) wS ρ hq (Nat.le_refl _) (by rw [he]; exact hc) h8 (by omega)
  rw [he]
  have : 2 * 3 ^ e ≤ (2 ^ ν * q - 2) * 3 ^ e := Nat.mul_le_mul_right _ (by omega)
  omega

theorem carry_upRun_le2 (n x : Nat) : carry x (List.replicate n true) ≤ 2 * 3 ^ n := by
  have h1 := carry_upRun n x
  have h2 : 3 ^ n ≤ 2 * 3 ^ n := Nat.le_mul_of_pos_left _ (by decide)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h1) h2

/-- the conclusions of the induction -/
def Concl (e p wS : Nat) : Prop :=
  (verts (route e p) p).Nodup ∧ SafeAll p (route e p) ∧ carry p (route e p) ≤ 2 * 3 ^ e ∧
  (∀ a ∈ verts (route e p) p, (∃ i, a = iterU i p) ∨ wS < a) ∧
  downs (route e p) + blen wS ≤ 11 + 5 * blen e

/-- a candidate at level `d` has bit length at most `11 + 5·blen d` -/
theorem cand_blen (h512 : T512Int) (d w : Nat) (hc : cand d w = true) (hw : 1 ≤ w) :
    blen w ≤ 11 + 5 * blen d := by
  have hcb := cand_bound h512 d w hc
  have h1 : d < 2 ^ blen d := blen_lt d
  have h2 : d ^ 5 ≤ (2 ^ blen d) ^ 5 := Nat.pow_le_pow_left (Nat.le_of_lt h1) 5
  have h3 : w < 2 ^ (11 + 5 * blen d) := by
    rw [Nat.pow_add, Nat.mul_comm 5, Nat.pow_mul]
    generalize (2 ^ blen d) ^ 5 = X at h2
    have : (2 : Nat) ^ 11 = 2048 := rfl
    omega
  exact blen_le w _ hw h3

/-- route from the top of a detour: the main induction -/
theorem claim (h512 : T512Int) (e : Nat) : ∀ vS, cand e (U vS) = true → 2 ^ 101 ≤ U vS →
    Concl e (U (drun (bdet (U vS)) vS)) (U vS) := by
  induction e using Nat.strongRecOn with
  | ind e IH =>
  intro vS hcS hS
  generalize hwS : U vS = wS at *
  obtain ⟨L, hLdef⟩ : ∃ L, blen wS = L := ⟨_, rfl⟩
  have hL : 102 ≤ L := by have := blen_gt wS 101 hS; omega
  have hwlt : wS < 2 ^ L := hLdef ▸ blen_lt wS
  have hwge : 2 ^ (L - 1) ≤ wS := hLdef ▸ pow_blen_le wS (by omega)
  rw [bdet_eq, hLdef]
  have hbL1 : 3 * L + 31 ≤ 8 * bL L := by unfold bL; omega
  have hbL2 : 8 * bL L ≤ 3 * L + 38 := by unfold bL; omega
  obtain ⟨_, hzS⟩ := detour_bottom vS L hL (hwS ▸ hwge)
  have htop := detour_top_le (bL L) vS
  rw [hwS] at htop
  generalize hzd : drun (bL L) vS = zS at *
  generalize hpd : U zS = p at *
  -- the detour top p
  have hzp : zS < p := by rw [← hpd]; exact lt_U zS (Nat.le_trans Nat.one_le_two_pow hzS)
  have hp40 : 2 ^ 40 ≤ p := by
    have : 2 ^ 40 ≤ 2 ^ (L - 2 - bL L) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hp4 : 4 ≤ p := Nat.le_trans (by decide) hp40
  have hpM : p ≤ 2 ^ (L - bL L) + 2 := by
    have e1 : 2 ^ L = 2 ^ (L - bL L) * 2 ^ bL L := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have e2 : 2 ^ (bL L + 1) = 2 * 2 ^ bL L := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 2 ^ bL L * p < 2 ^ bL L * (2 ^ (L - bL L) + 2 + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (2 ^ bL L) (2 ^ (L - bL L)), ← e1]; omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hpw : p < 2 ^ L := by
    have : 2 ^ (L - bL L) + 2 < 2 ^ L := by
      have h1 : 2 ^ (L - bL L) * 2 ≤ 2 ^ L := by
        rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have : 4 ≤ 2 ^ (L - bL L) := by
        have : 2 ^ 2 ≤ 2 ^ (L - bL L) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      omega
    omega
  have hp8 : 24 ^ 5 * p ^ 8 ≤ wS ^ 5 := by
    have h1 : p ^ 8 ≤ (2 ^ (L - bL L) + 2) ^ 8 := Nat.pow_le_pow_left hpM 8
    have h2 := pow8_top (L - bL L) (by omega)
    have h3 : 2 ^ (8 * (L - bL L) + 26) ≤ (2 ^ (L - 1)) ^ 5 := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : (2 ^ (L - 1)) ^ 5 ≤ wS ^ 5 := Nat.pow_le_pow_left hwge 5
    calc 24 ^ 5 * p ^ 8 ≤ 24 ^ 5 * (2 ^ (L - bL L) + 2) ^ 8 := Nat.mul_le_mul_left _ h1
      _ ≤ 2 ^ (8 * (L - bL L) + 26) := h2
      _ ≤ wS ^ 5 := Nat.le_trans h3 h4
  obtain ⟨ν, qq, hqq, hpν⟩ := two_adic p (by omega)
  have hν : ν < L := by
    have : 2 ^ ν ≤ p := by
      rw [hpν]; have : 1 ≤ qq := by omega
      exact Nat.le_mul_of_pos_right _ this
    exact lt_of_pow2_lt _ _ (Nat.lt_of_le_of_lt this hpw)
  have hcSt := cand_true e wS hcS
  have hLe : L ≤ 11 + 5 * blen e := by rw [← hLdef]; exact cand_blen h512 e wS hcS (by omega)
  rcases route_split e p with ⟨hr, htest⟩ | ⟨k, e', he, htest, hc', hr⟩
  · -- the last segment: a pure up-run of e ≥ L + 1 steps
    have hcb := cand_bound h512 e wS hcS
    have he1 : L + 1 ≤ e := by
      rcases Nat.lt_or_ge L e with h | h
      · omega
      · exfalso
        have : e ^ 5 ≤ L ^ 5 := Nat.pow_le_pow_left h 5
        have := master5 L hL
        omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hr, verts_replicate_true]
      exact nodup_map_range _ _ (fun i j hij _ => Nat.ne_of_lt (iterU_lt i j p (by omega) hij))
    · rw [hr]
      have key : SafeAll p (List.replicate e true ++ []) := by
       apply SafeAll_upRun e p []
       · intro i hi
         rcases Nat.eq_zero_or_pos i with h0 | h0
         · subst h0
           rw [Nat.sub_zero, List.append_nil]
           show Safe p (List.replicate e true)
           rw [hpν]
           apply safe_top ν qq e wS _ hqq (ups_replicate_true e)
             ⟨List.replicate (e - (ν + 1)) true, by rw [List.replicate_append_replicate]; congr 1; omega⟩ hcS
             (hpν ▸ hp8) (hpν ▸ hp4)
           exact carry_upRun_le2 e _
         · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
           rw [List.append_nil]
           have ht := htest i' (by omega)
           have hu : ups (List.replicate (e - (i' + 1)) true) = e - (i' + 1) := ups_replicate_true _
           apply safe_R _ _ (Nat.le_trans hp4 (iterU_ge _ _ (by omega))) (by rw [hu]; omega)
           · rw [hu]; rw [show e - (i' + 1) = e - i' - 1 by omega]; exact ht
           · rw [hu]; exact carry_upRun_le2 _ _
       · trivial
      rwa [List.append_nil] at key
    · rw [hr]; exact carry_upRun_le2 e p
    · intro a ha
      rw [hr, verts_replicate_true] at ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
      exact Or.inl ⟨i, rfl⟩
    · rw [hr, downs_replicate_true]; omega
  · -- a detour at the next candidate w' = U v, v = U^k p
    obtain ⟨v, hvd⟩ : ∃ v, iterU k p = v := ⟨_, rfl⟩
    have hUv : iterU (k + 1) p = U v := by rw [iterU_succ', hvd]
    have hcS' : cand e wS = true := hcS
    have hc'v : cand e' (U v) = true := by rw [← hvd]; exact hc'
    -- separation: k ≥ 6L + 1
    have hsep := cand_sep h512 wS e (U v) e' hcS' hc'v (by omega)
    rw [show e - e' = k + 1 by omega] at hsep
    have hlow := iterU_lower (k + 1) p
    rw [hUv] at hlow
    have hk : 6 * L + 1 ≤ k := by
      rcases hsep with h | h
      · rcases Nat.lt_or_ge k (6 * L + 1) with hk | hk
        · exfalso
          have : (k + 1) ^ 5 ≤ (6 * L + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
          have := master6 L hL
          omega
        · exact hk
      · exfalso
        have m7 := master7 (k + 1)
        have h1 : 2 ^ 40 * 3 ^ (k + 1) ≤ 2 ^ (k + 1) * U v := by
          calc 2 ^ 40 * 3 ^ (k + 1) ≤ p * 3 ^ (k + 1) := Nat.mul_le_mul_right _ hp40
            _ = 3 ^ (k + 1) * p := Nat.mul_comm _ _
            _ ≤ 2 ^ (k + 1) * U v := hlow
        have h2 : 2 ^ (k + 1) * U v ≤ 2 ^ (k + 1) * (3888 * (k + 1) ^ 5 + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        have h3 : 2 ^ (k + 1) * (3888 * (k + 1) ^ 5 + 4) = (3888 * (k + 1) ^ 5 + 4) * 2 ^ (k + 1) :=
          Nat.mul_comm _ _
        omega
    -- heights of v and of the new candidate
    have hvp : 2 ^ (3 * L) ≤ v := by
      have hl := iterU_lower k p
      rw [hvd] at hl
      have := grow_half k p v hl
      have : 2 ^ (3 * L) ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ (k / 2) ≤ 2 ^ (k / 2) * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hvU : v < U v := lt_U v (Nat.le_trans Nat.one_le_two_pow hvp)
    obtain ⟨L', hL'def⟩ : ∃ L', blen (U v) = L' := ⟨_, rfl⟩
    have hL' : 3 * L + 1 ≤ L' := by
      have := blen_gt (U v) (3 * L) (by omega); omega
    have hw'lt : U v < 2 ^ L' := hL'def ▸ blen_lt (U v)
    have hw'ge : 2 ^ (L' - 1) ≤ U v := hL'def ▸ pow_blen_le (U v) (by omega)
    have hb'1 : 3 * L' + 31 ≤ 8 * bL L' := by unfold bL; omega
    have hb'2 : 8 * bL L' ≤ 3 * L' + 38 := by unfold bL; omega
    have hw101 : 2 ^ 101 ≤ U v := by
      have : 2 ^ 101 ≤ 2 ^ (3 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨hv', hz'⟩ := detour_bottom v L' (by omega) hw'ge
    have hb' : bdet (U v) = bL L' := by rw [bdet_eq, hL'def]
    -- the induction hypothesis at the next detour top
    have IHc := IH e' (by omega) v hc'v hw101
    rw [hvd, hb'] at hr
    rw [hb'] at IHc
    obtain ⟨hND, hSA, hCp, hO4, hdn⟩ := IHc
    have hz2 := master2 L' (by omega)
    have hv1 := master1 L' (by omega)
    have hzz : 128 * (5 * bL L' + 3) ^ 6 + 2 ≤ drun (bL L') v := Nat.le_trans hz2 hz'
    have hvv : 2 ^ (bL L' + 4) * (4 * (6 * bL L' + 18) ^ 5 + 1) ≤ v := Nat.le_trans hv1 hv'
    have hcomb := combine h512 p k (bL L') (route e' (U (drun (bL L') v))) (by omega)
      (by rw [hvd]; exact hzz) (by rw [hvd]; exact hND) (by rw [hvd]; exact hO4)
    rw [hvd] at hcomb
    have hz10 : 10 ≤ drun (bL L') v := by
      have : 10 ≤ 128 * (5 * bL L' + 3) ^ 6 + 2 := by
        have : 1 ≤ (5 * bL L' + 3) ^ 6 := Nat.one_le_pow _ _ (by omega)
        omega
      omega
    have hsafe := combine_safe h512 p k (bL L') e' 1 (route e' (U (drun (bL L') v))) (ups_route _ _)
      (by rw [hvd]; exact hc'v) (by rw [hvd]; omega) (by rw [hvd]; exact hz10) (by rw [hvd]; exact hCp)
      (by rw [hvd]; exact hvv)
      (by
        intro i hi1 hi2
        have := htest (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega, show e - (i - 1) - 1 = k - i + 1 + e' by omega] at this
        exact this)
      (fun i _ => Nat.le_trans hp4 (iterU_ge _ _ (by omega)))
    rw [hvd] at hsafe
    obtain ⟨hsR, hsD⟩ := hsafe
    -- size facts
    have hpv : (p + 1) * 2 ^ (bL L' + 2) ≤ v + 1 := by
      have h1 : (p + 1) * 2 ^ (bL L' + 2) ≤ 2 ^ L * 2 ^ (bL L' + 2) := Nat.mul_le_mul_right _ (by omega)
      have h2 : 2 ^ L * 2 ^ (bL L' + 2) ≤ 2 ^ (L' - 2) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hzw : wS < drun (bL L') v := by
      have : 2 ^ L ≤ 2 ^ (L' - 2 - bL L') := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    -- the carry at p
    have hCv := carry_v_bound v (bL L') e' (route e' (U (drun (bL L') v))) (ups_route _ _) hCp
    have hcarry : carry p (route e p) ≤ 2 * 3 ^ e := by
      rw [hr, carry_append, ups_D_U, ups_route, List.length_replicate, walk_replicate_true, hvd]
      have hcu := carry_upRun k p
      have hup := iterU_upper k p
      rw [hvd] at hup
      generalize carry p (List.replicate k true) = Cp at hcu
      generalize carry v (List.replicate (bL L') false ++ true :: route e' (U (drun (bL L') v))) = Cv at hCv
      have e2 : 3 ^ e = 3 ^ k * 3 ^ (e' + 1) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e2]
      generalize 3 ^ (e' + 1) = Q at hCv ⊢
      generalize 2 ^ (bL L' + 2) = G at hCv hpv
      generalize 2 ^ k = T2 at hcu hup ⊢
      generalize 3 ^ k = T3 at hcu hup ⊢
      have hTG : T2 * G ≤ T3 := by
        have h1 : (T2 * G) * (p + 1) ≤ T3 * (p + 1) := by
          calc (T2 * G) * (p + 1) = T2 * ((p + 1) * G) := by ac_rfl
            _ ≤ T2 * (v + 1) := Nat.mul_le_mul_left _ hpv
            _ = T2 * v + T2 := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ T3 * (p + 1) := hup
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have h1 : Q * Cp ≤ Q * T3 := Nat.mul_le_mul_left _ (by omega)
      have h2 : T2 * Cv ≤ T3 * Q := by
        calc T2 * Cv ≤ T2 * (G * Q) := Nat.mul_le_mul_left _ hCv
          _ = (T2 * G) * Q := by rw [Nat.mul_assoc]
          _ ≤ T3 * Q := Nat.mul_le_mul_right _ hTG
      have e3 : 2 * (T3 * Q) = Q * T3 + T3 * Q := by rw [Nat.mul_comm Q T3]; omega
      rw [e3]; exact Nat.add_le_add h1 h2
    refine ⟨?_, ?_, hcarry, ?_, ?_⟩
    · rw [hr]; exact hcomb.1
    · rw [hr]
      apply SafeAll_upRun k p
      · intro i hi
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          rw [Nat.sub_zero]
          show Safe p _
          have hcr := hcarry
          rw [hr] at hcr
          rw [hpν] at hcr ⊢
          apply safe_top ν qq e wS _ hqq (by rw [← hr, ups_route])
            ⟨List.replicate (k - (ν + 1)) true ++
                (List.replicate (bL L') false ++ true :: route e' (U (drun (bL L') v))), by
              rw [← List.append_assoc (List.replicate (ν + 1) true), List.replicate_append_replicate,
                Nat.add_sub_cancel' (show ν + 1 ≤ k by omega)]⟩ hcS
            (hpν ▸ hp8) (hpν ▸ hp4) hcr
        · exact hsR i h0 hi
      · rw [hvd]
        apply SafeAll_downRun
        · intro t ht; exact hsD t (Nat.le_of_lt ht)
        · refine ⟨?_, hSA⟩
          have := hsD (bL L') (Nat.le_refl _)
          rw [Nat.sub_self] at this; exact this
    · intro a ha
      rw [hr] at ha
      rcases hcomb.2 a ha with ⟨i, _, rfl⟩ | h
      · exact Or.inl ⟨i, rfl⟩
      · right; omega
    · rw [hr, downs_append, downs_append, downs_replicate_true, downs_replicate_false]
      show 0 + (bL L' + (0 + downs (route e' (U (drun (bL L') v))))) + blen wS ≤ 11 + 5 * blen e
      rw [hLdef]
      have : blen e' ≤ blen e := blen_mono e' e (by obtain ⟨h, _⟩ := cand_true e' _ hc'v; exact h) (by omega)
      rw [hL'def] at hdn
      omega

end Q281L
