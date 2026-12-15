import Q281L.DArith

/-!
# Q281 round 5: the safe classes of the detour construction

* `safe_Dr`: a vertex of the down-run of a detour (`σ = D^j U ρ`) is never met (class (i), `Δ_(d*+1) ≥ 3^(d*)`).
* `safe_P`: the detour top `p` (valuation floor, class (ii)).
* `safe_Rp`: a ray vertex `k` up-steps below a detour start (generalized separation against the candidate).
-/

namespace Q281L

open Q281Gaps

theorem ups_cons_true (ρ : List Bool) : ups (true :: ρ) = ups ρ + 1 := by simp [ups]; omega

theorem ups_D_U (j : Nat) (ρ : List Bool) : ups (List.replicate j false ++ true :: ρ) = ups ρ + 1 := by
  rw [ups_append, ups_replicate_false, ups_cons_true]; omega

/-- for a candidate with `w* ≥ 16`, `nexp (d+1) = nexp d + 2` and `Δ_(d+1) ≥ 3^d` -/
theorem cand_succ (dS wS : Nat) (hcand : (2 ^ nexp dS - 3 ^ dS) * wS ≤ 4 * 2 ^ nexp dS) (hw : 16 ≤ wS) :
    nexp (dS + 1) = nexp dS + 2 ∧ 3 ^ dS ≤ 2 ^ nexp (dS + 1) - 3 ^ (dS + 1) := by
  have h1 := nexp_lt dS
  have h2 := nexp_le dS
  generalize hN : nexp dS = N at *
  generalize hQ : 3 ^ dS = Q at *
  have hD : 2 * (2 ^ N - Q) ≤ Q := by
    have : (2 ^ N - Q) * 16 ≤ (2 ^ N - Q) * wS := Nat.mul_le_mul_left _ hw
    omega
  have e3 : 3 ^ (dS + 1) = 3 * Q := by rw [Nat.pow_succ, hQ, Nat.mul_comm]
  have e4 : 2 ^ (N + 2) = 4 * 2 ^ N := by rw [Nat.pow_add]; omega
  have hu : N + 2 = nexp (dS + 1) := by
    apply nexp_unique
    · rw [e3, e4]; omega
    · rw [e3, e4]; omega
  refine ⟨hu.symm, ?_⟩
  rw [← hu, e3, e4]; omega

/-- class (Dr): a down-run vertex `z` with `D^j(z) = z_b`, then `U`, then `ρ` -/
theorem safe_Dr (j z dS wS G : Nat) (ρ : List Bool) (hρ : ups ρ = dS)
    (hcand : (2 ^ nexp dS - 3 ^ dS) * wS ≤ 4 * 2 ^ nexp dS) (hw : 16 ≤ wS)
    (hG : carry (U (drun j z)) ρ ≤ G * 3 ^ dS) (hzb : 6 + 2 * G ≤ drun j z) :
    Safe z (List.replicate j false ++ true :: ρ) := by
  have hups := ups_D_U j ρ
  rw [hρ] at hups
  obtain ⟨hN1, hΔ⟩ := cand_succ dS wS hcand hw
  have hdr := carry_downRun_le j z (true :: ρ)
  rw [ups_cons_true, hρ] at hdr
  generalize hzb' : drun j z = zb at *
  have hcU : carry zb (true :: ρ) ≤ 3 ^ dS + 2 * (G * 3 ^ dS) := by
    show (zb % 2) * 3 ^ ups ρ + 2 * carry (step true zb) ρ ≤ _
    rw [hρ]
    have : (zb % 2) * 3 ^ dS ≤ 3 ^ dS := by
      calc (zb % 2) * 3 ^ dS ≤ 1 * 3 ^ dS := Nat.mul_le_mul_right _ (by omega)
        _ = 3 ^ dS := Nat.one_mul _
    have : carry (step true zb) ρ ≤ G * 3 ^ dS := hG
    omega
  have hz : (zb - 1) * 2 ^ j < z := ((drun_eq_iff j z zb (by omega)).1 hzb').1
  have e3 : 3 ^ (dS + 1) = 3 * 3 ^ dS := by rw [Nat.pow_succ, Nat.mul_comm]
  -- the carry bound
  have hC : carry z (List.replicate j false ++ true :: ρ) + 3 ^ (dS + 1) ≤ 2 ^ j * ((4 + 2 * G) * 3 ^ dS) := by
    calc _ ≤ 2 ^ j * (carry zb (true :: ρ) + 3 ^ (dS + 1)) := hdr
      _ ≤ 2 ^ j * ((4 + 2 * G) * 3 ^ dS) := by
        apply Nat.mul_le_mul_left
        rw [e3, Nat.add_mul, Nat.mul_assoc]; omega
  have hj : (4 + 2 * G) * 2 ^ j ≤ z - 1 := by
    have : (4 + 2 * G) * 2 ^ j ≤ (zb - 1) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
    omega
  have hz3 : 3 ≤ z := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have : 5 * 1 ≤ (zb - 1) * 2 ^ j := Nat.mul_le_mul (by omega) this
    omega
  have key : carry z (List.replicate j false ++ true :: ρ) + 3 ^ (dS + 1) ≤ (z - 1) * 3 ^ dS := by
    calc _ ≤ 2 ^ j * ((4 + 2 * G) * 3 ^ dS) := hC
      _ = ((4 + 2 * G) * 2 ^ j) * 3 ^ dS := by ac_rfl
      _ ≤ (z - 1) * 3 ^ dS := Nat.mul_le_mul_right _ hj
  apply safe_i z _ hz3 (by omega)
  · rw [hups, e3]
    have : (z - 1) * 3 ^ dS ≤ (z - 2) * (3 * 3 ^ dS) := by
      rw [← Nat.mul_assoc]; apply Nat.mul_le_mul_right; omega
    omega
  · rw [hups, hN1]
    calc 3 ^ (dS + 1) + carry z (List.replicate j false ++ true :: ρ) ≤ (z - 1) * 3 ^ dS := by omega
      _ ≤ (z - 1) * (2 ^ (nexp dS + 2) - 3 ^ (dS + 1)) := by
        apply Nat.mul_le_mul_left; rw [← hN1]; exact hΔ

/-- `24·p·3^ν ≤ W·2^ν` from `2^ν ≤ p` and `24^5·p^8 ≤ W^5` -/
theorem pow8_bound (p W ν : Nat) (hν : 2 ^ ν ≤ p) (h8 : 24 ^ 5 * p ^ 8 ≤ W ^ 5) :
    24 * p * 3 ^ ν ≤ W * 2 ^ ν := by
  have h243 : 3 ^ (5 * ν) ≤ 2 ^ (3 * ν) * 2 ^ (5 * ν) := by
    calc 3 ^ (5 * ν) = (3 ^ 5) ^ ν := Nat.pow_mul 3 5 ν
      _ ≤ (2 ^ 8) ^ ν := Nat.pow_le_pow_left (by decide) ν
      _ = 2 ^ (3 * ν) * 2 ^ (5 * ν) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have hp3 : 2 ^ (3 * ν) ≤ p ^ 3 := by rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hν 3
  have : (24 * p * 3 ^ ν) ^ 5 ≤ (W * 2 ^ ν) ^ 5 := by
    calc (24 * p * 3 ^ ν) ^ 5 = 24 ^ 5 * p ^ 5 * 3 ^ (5 * ν) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm ν 5]
      _ ≤ 24 ^ 5 * p ^ 5 * (2 ^ (3 * ν) * 2 ^ (5 * ν)) := Nat.mul_le_mul_left _ h243
      _ ≤ 24 ^ 5 * p ^ 5 * (p ^ 3 * 2 ^ (5 * ν)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3)
      _ = (24 ^ 5 * p ^ 8) * 2 ^ (5 * ν) := by
          rw [show p ^ 8 = p ^ 5 * p ^ 3 by rw [← Nat.pow_add]]; ac_rfl
      _ ≤ W ^ 5 * 2 ^ (5 * ν) := Nat.mul_le_mul_right _ h8
      _ = (W * 2 ^ ν) ^ 5 := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm ν 5]
  exact (Nat.pow_le_pow_iff_left (by decide)).1 this

/-- class (P): the detour top `p = 2^ν·q`, followed by at least `ν+1` up-steps -/
theorem safe_P (ν q r wS : Nat) (ρ : List Bool) (hq : q % 2 = 1) (hr : ν + 1 ≤ r)
    (hcand : (2 ^ nexp (r + ups ρ) - 3 ^ (r + ups ρ)) * wS ≤ 4 * 2 ^ nexp (r + ups ρ))
    (h8 : 24 ^ 5 * (2 ^ ν * q) ^ 8 ≤ wS ^ 5) (hp3 : 3 ≤ 2 ^ ν * q)
    (hC : carry (2 ^ ν * q) (List.replicate r true ++ ρ) ≤ (2 ^ ν * q - 2) * 3 ^ (r + ups ρ)) :
    Safe (2 ^ ν * q) (List.replicate r true ++ ρ) := by
  have hups : ups (List.replicate r true ++ ρ) = r + ups ρ := by rw [ups_append, ups_replicate_true]
  have hvf := valuation_floor ν q r ρ hq hr
  generalize hp : 2 ^ ν * q = p at *
  have hν : 2 ^ ν ≤ p := by rw [← hp]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hpw := pow8_bound p wS ν hν h8
  generalize hd : r + ups ρ = d at *
  have hd1 : 1 ≤ d := by omega
  have hlt2 := nexp_lt2 d hd1
  have hlt := nexp_lt d
  apply safe_ii p _ hp3 (by rw [hups]; exact hd1) (by rw [hups]; exact hC)
  rw [hups]
  generalize hC' : carry p (List.replicate r true ++ ρ) = C at *
  have e3 : 3 ^ d = 3 * 3 ^ ν * 3 ^ (d - ν - 1) := by
    rw [Nat.mul_comm 3 (3 ^ ν), ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  -- p·Δ·w* < w*·C
  have hwpos : 0 < wS := by
    rcases Nat.eq_zero_or_pos wS with h | h
    · rw [h] at hpw; have : 0 < 24 * p * 3 ^ ν := by
        have := Nat.pow_pos (n := ν) (by decide : 0 < 3); exact Nat.mul_pos (by omega) this
      omega
    · exact h
  have k1 : p * (2 ^ nexp d - 3 ^ d) * wS ≤ p * (4 * 2 ^ nexp d) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hcand
  have k2 : p * (4 * 2 ^ nexp d) < 8 * p * 3 ^ d := by
    have hp0 : 0 < p := by omega
    calc p * (4 * 2 ^ nexp d) < p * (4 * (2 * 3 ^ d)) := Nat.mul_lt_mul_of_pos_left (by omega) hp0
      _ = p * (8 * 3 ^ d) := by congr 1; omega
      _ = 8 * p * 3 ^ d := by ac_rfl
  have k3 : 8 * p * 3 ^ d = 8 * 3 * p * 3 ^ ν * 3 ^ (d - ν - 1) := by rw [e3]; ac_rfl
  have hpw' : 8 * 3 * p * 3 ^ ν ≤ wS * 2 ^ ν := hpw
  have k4 : 8 * 3 * p * 3 ^ ν * 3 ^ (d - ν - 1) ≤ wS * 2 ^ ν * 3 ^ (d - ν - 1) := Nat.mul_le_mul_right _ hpw'
  have k5 : wS * 2 ^ ν * 3 ^ (d - ν - 1) ≤ wS * C := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hvf
  have : p * (2 ^ nexp d - 3 ^ d) * wS < C * wS := by
    rw [Nat.mul_comm C wS]; omega
  exact Nat.lt_of_mul_lt_mul_right this

/-- `nexp d1 - nexp d2 ≤ 2·(d1 - d2)` -/
theorem nexp_diff (d1 d2 : Nat) (hd : d2 ≤ d1) (h1 : 1 ≤ d1) : nexp d1 ≤ nexp d2 + 2 * (d1 - d2) := by
  have a1 := nexp_lt2 d1 h1
  have a2 := nexp_lt d2
  obtain ⟨e, rfl⟩ : ∃ e, d1 = d2 + e := ⟨d1 - d2, by omega⟩
  rw [Nat.add_sub_cancel_left]
  rcases Nat.lt_or_ge (nexp d2 + 2 * e) (nexp (d2 + e)) with hc | hc
  · exfalso
    have hc' : nexp d2 + 2 * e + 1 ≤ nexp (d2 + e) := by omega
    have : 2 ^ (nexp d2 + 2 * e + 1) ≤ 2 ^ nexp (d2 + e) := Nat.pow_le_pow_right (by decide) hc'
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_mul] at this
    rw [Nat.pow_add] at a1
    have h34 : 3 ^ e ≤ (2 ^ 2) ^ e := Nat.pow_le_pow_left (by decide) e
    have h5 : 3 ^ d2 * 3 ^ e < 2 ^ nexp d2 * (2 ^ 2) ^ e := by
      calc 3 ^ d2 * 3 ^ e < 2 ^ nexp d2 * 3 ^ e := Nat.mul_lt_mul_of_pos_right a2 (Nat.pow_pos (by decide))
        _ ≤ 2 ^ nexp d2 * (2 ^ 2) ^ e := Nat.mul_le_mul_left _ h34
    generalize 3 ^ d2 * 3 ^ e = A at *
    generalize 2 ^ nexp d2 * (2 ^ 2) ^ e = B at *
    generalize 2 ^ nexp (d2 + e) = C at *
    omega
  · exact hc

/-- class (R'): a ray vertex `w` that is `k ≥ 1` up-steps below the start `v = U^k(w)` of a detour at the
candidate `w* = U(v)`, in the case `3^k < 2^k·G_v` -/
theorem safe_Rp (h512 : T512Int) (k b dS wS GV w : Nat) (ρ : List Bool) (hk : 1 ≤ k) (hρ : ups ρ = dS)
    (hdS : 1 ≤ dS) (hcand : (2 ^ nexp dS - 3 ^ dS) * wS ≤ 4 * 2 ^ nexp dS) (hwS : iterU k w < wS)
    (hGV : carry (iterU k w) (List.replicate b false ++ true :: ρ) ≤ GV * 3 ^ (dS + 1))
    (hR : 3 ^ k < 2 ^ k * GV) (hv : 4 * GV * (4 * (3 * (k + 1)) ^ 5 + 1) ≤ iterU k w) (hw3 : 3 ≤ w) :
    Safe w (List.replicate k true ++ (List.replicate b false ++ true :: ρ)) := by
  have hups : ups (List.replicate k true ++ (List.replicate b false ++ true :: ρ)) = k + (dS + 1) := by
    rw [ups_append, ups_replicate_true, ups_D_U, hρ]
  have hca := carry_append (List.replicate k true) (List.replicate b false ++ true :: ρ) w
  rw [ups_D_U, hρ, List.length_replicate, walk_replicate_true] at hca
  have hcu := carry_upRun k w
  have hup := iterU_upper k w
  generalize hv' : iterU k w = v at *
  generalize hδ : carry v (List.replicate b false ++ true :: ρ) = Cv at *
  generalize hCweq : carry w (List.replicate k true ++ (List.replicate b false ++ true :: ρ)) = Cw at *
  generalize hcuk : carry w (List.replicate k true) = Ck at *
  have hGV1 : 1 ≤ GV := by
    rcases Nat.eq_zero_or_pos GV with h | h
    · rw [h, Nat.mul_zero] at hR; exact absurd hR (Nat.not_lt_zero _)
    · exact h
  -- Cw ≤ 3^(dS+1)·(3^k + 2^k·GV)
  generalize hQ : 3 ^ (dS + 1) = Q at *
  generalize hT3 : 3 ^ k = T3 at *
  generalize hT2 : 2 ^ k = T2 at *
  have hT2p : 1 ≤ T2 := by rw [← hT2]; exact Nat.one_le_two_pow
  have hQp : 1 ≤ Q := by rw [← hQ]; exact Nat.one_le_pow _ _ (by decide)
  have hCw : Cw ≤ Q * (T3 + T2 * GV) := by
    have h1 : Q * Ck ≤ Q * T3 := Nat.mul_le_mul_left _ (by omega)
    have h2 : T2 * Cv ≤ T2 * (GV * Q) := Nat.mul_le_mul_left _ hGV
    rw [hca, Nat.mul_add]
    calc Q * Ck + T2 * Cv ≤ Q * T3 + T2 * (GV * Q) := Nat.add_le_add h1 h2
      _ = Q * T3 + Q * (T2 * GV) := by ac_rfl
  -- heights: (w+1)·3^k ≥ 2^k·v + 2^k
  have hv8 : 8 * GV ≤ v := by
    have : 4 * GV * 2 ≤ 4 * GV * (4 * (3 * (k + 1)) ^ 5 + 1) := by
      apply Nat.mul_le_mul_left
      have : 1 ≤ (3 * (k + 1)) ^ 5 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hW1 : T2 * v + T2 ≤ T3 * (w + 1) := hup
  -- (w - 1)·3^k ≥ 2^k·v - 2·2^k·GV
  have hwm : T2 * v < (w - 1) * T3 + 2 * (T2 * GV) := by
    have e : T3 * (w + 1) = (w - 1) * T3 + 2 * T3 := by
      obtain ⟨u', rfl⟩ : ∃ u', w = u' + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
    omega
  -- side condition: Cw ≤ (w - 2)·3^(k + dS + 1)
  have hside : Cw ≤ (w - 2) * (T3 * Q) := by
    have hk2 : T3 + T2 * GV ≤ (w - 2) * T3 := by
      -- (w - 3)·T3 ≥ T2·v - 4·T2·GV ≥ T2·GV
      have hv5 : T2 * (5 * GV) ≤ T2 * v := Nat.mul_le_mul_left _ (by omega)
      have e2 : (w - 2) * T3 + T3 = (w - 1) * T3 := by
        obtain ⟨u', rfl⟩ : ∃ u', w = u' + 2 := ⟨w - 2, by omega⟩
        simp only [Nat.add_sub_cancel, show u' + 2 - 1 = u' + 1 by omega, Nat.add_mul, Nat.one_mul]
      have e5 : T2 * (5 * GV) = 5 * (T2 * GV) := by ac_rfl
      rw [e5] at hv5
      generalize T2 * GV = A at *
      generalize (w - 2) * T3 = P2 at *
      generalize (w - 1) * T3 = P1 at *
      generalize T2 * v = B at *
      omega
    calc Cw ≤ Q * (T3 + T2 * GV) := hCw
      _ ≤ Q * ((w - 2) * T3) := Nat.mul_le_mul_left _ hk2
      _ = (w - 2) * (T3 * Q) := by ac_rfl
  intro τ he
  have hcol := collide w _ τ hw3 (by rw [hups]; omega) (by rw [hups, hCweq, Nat.pow_add, hT3, hQ]; exact hside) he
  rw [hups, hCweq] at hcol
  obtain ⟨hc1, _⟩ := hcol
  -- the two near-resonances
  have hd1 : 1 ≤ k + (dS + 1) := by omega
  have a1 := nexp_lt (k + (dS + 1))
  have a2 := nexp_lt2 (k + (dS + 1)) hd1
  have b1 := nexp_lt dS
  have b2 := nexp_lt2 dS hdS
  have hf := nexp_diff (k + (dS + 1)) dS (by omega) hd1
  have e3 : 3 ^ (k + (dS + 1)) = T3 * Q := by rw [Nat.pow_add, hT3, hQ]
  rw [e3] at hc1 a1 a2
  generalize hN1 : nexp (k + (dS + 1)) = N1 at *
  have hQX : T3 * Q + Cw ≤ Q * (2 * T3 + T2 * GV) := by
    rw [show 2 * T3 + T2 * GV = T3 + (T3 + T2 * GV) by omega, Nat.mul_add, Nat.mul_comm Q T3]
    omega
  generalize hX : 2 * T3 + T2 * GV = X at *
  -- W := v / (4·GV)
  have hW : v / (4 * GV) * (4 * GV) ≤ v := Nat.div_mul_le_self v (4 * GV)
  have hWbig : 4 * (3 * (k + 1)) ^ 5 + 1 ≤ v / (4 * GV) := by
    rw [Nat.le_div_iff_mul_le (by omega)]; rw [Nat.mul_comm]; exact hv
  generalize hWd : v / (4 * GV) = W at *
  -- X < 3·2^k·GV
  have hX3 : X ≤ 3 * (T2 * GV) := by omega
  -- W·X ≤ (w - 1)·3^k
  have hWX : W * X ≤ (w - 1) * T3 := by
    have s1 : W * X * 4 ≤ W * (3 * (T2 * GV)) * 4 := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
    have s2 : W * (3 * (T2 * GV)) * 4 = 3 * T2 * (W * (4 * GV)) := by ac_rfl
    have s3 : 3 * T2 * (W * (4 * GV)) ≤ 3 * T2 * v := Nat.mul_le_mul_left _ hW
    have s4 : T2 * (8 * GV) ≤ T2 * v := Nat.mul_le_mul_left _ hv8
    have s5 : 3 * T2 * v = 3 * (T2 * v) := by ac_rfl
    rw [Nat.mul_left_comm] at s4
    generalize T2 * v = B at *
    generalize T2 * GV = A at *
    omega
  -- (2^N1 - 3^d1)·W ≤ 2^N1
  have g1 : (2 ^ N1 - T3 * Q) * W ≤ 2 ^ N1 := by
    have : (2 ^ N1 - T3 * Q) * W * X < 2 ^ N1 * X := by
      calc (2 ^ N1 - T3 * Q) * W * X = (2 ^ N1 - T3 * Q) * (W * X) := by ac_rfl
        _ ≤ (2 ^ N1 - T3 * Q) * ((w - 1) * T3) := Nat.mul_le_mul_left _ hWX
        _ = (w - 1) * (2 ^ N1 - T3 * Q) * T3 := by ac_rfl
        _ < (T3 * Q + Cw) * T3 := Nat.mul_lt_mul_of_pos_right hc1 (by omega)
        _ ≤ (Q * X) * T3 := Nat.mul_le_mul_right _ hQX
        _ = (T3 * Q) * X := by ac_rfl
        _ ≤ 2 ^ N1 * X := Nat.mul_le_mul_right _ (Nat.le_of_lt a1)
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right this)
  have g2 : (2 ^ nexp dS - 3 ^ dS) * W ≤ 2 ^ nexp dS := by
    have : 4 * W ≤ wS := by
      have : W * (4 * GV) ≥ W * 4 := Nat.mul_le_mul_left _ (by omega)
      omega
    have : (2 ^ nexp dS - 3 ^ dS) * (4 * W) ≤ (2 ^ nexp dS - 3 ^ dS) * wS := Nat.mul_le_mul_left _ this
    rw [Nat.mul_left_comm] at this
    omega
  have hsep := gen_sep h512 (k + (dS + 1)) dS N1 (nexp dS) W (by omega) (by rw [e3]; exact a1)
    (by rw [e3]; exact a2) b1 (Nat.le_of_lt b2 |> fun _ => b2) (by rw [e3]; exact g1) g2
  have hfe : k + (dS + 1) - dS + (N1 - nexp dS) ≤ 3 * (k + 1) := by omega
  have : (k + (dS + 1) - dS + (N1 - nexp dS)) ^ 5 ≤ (3 * (k + 1)) ^ 5 := Nat.pow_le_pow_left hfe 5
  omega

end Q281L
