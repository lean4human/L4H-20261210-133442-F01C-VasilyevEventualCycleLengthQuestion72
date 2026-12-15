import Q281L.CertPiece
import Q281L.LemmaS

/-!
# Q281 round 5: the plain construction (one up-run, one down-run)

For a checked piece and a length `l` whose `R_l` lies in the piece's R-interval, the cycle is: the template path
`π` from `y` to `x`, the up-run `U^(ρ+A)` from `x` to `T`, and the down-run `D^s` from `T` back to `y`, with
`A = a0 − (j + aP + ρ)` and `s = l − (m + ρ + A)`.  Landing and the shallow vertices are the certificate's
(`Q281L.CertPiece`); a deep up-run vertex `w` that met the down-run would close a walk with all vertices `≥ w`,
which Lemma S forbids as soon as `128·l^6 < 2^101` (`plain_cycle`).
-/

namespace Q281L

open Q281Gaps

theorem ups_replicate_true (n : Nat) : ups (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ k ih => show 1 + ups (List.replicate k true) = k + 1; rw [ih]; omega

theorem carry_upRun (n x : Nat) : carry x (List.replicate n true) + 2 ^ n ≤ 3 ^ n := by
  induction n generalizing x with
  | zero => simp [carry]
  | succ k ih =>
    have ih' := ih (U x)
    show (x % 2) * 3 ^ ups (List.replicate k true) + 2 * carry (step true x) (List.replicate k true) + 2 ^ (k + 1)
      ≤ 3 ^ (k + 1)
    rw [ups_replicate_true, Nat.pow_succ, Nat.pow_succ]
    have : x % 2 ≤ 1 := by omega
    have h1 : (x % 2) * 3 ^ k ≤ 3 ^ k := by
      calc (x % 2) * 3 ^ k ≤ 1 * 3 ^ k := Nat.mul_le_mul_right _ this
        _ = 3 ^ k := Nat.one_mul _
    show (x % 2) * 3 ^ k + 2 * carry (U x) (List.replicate k true) + 2 ^ k * 2 ≤ 3 ^ k * 3
    omega

theorem verts_concat (ss : List Bool) (x : Nat) : verts ss x = (verts ss x).dropLast ++ [walk ss x] := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    show x :: verts ss (step s x) = (x :: verts ss (step s x)).dropLast ++ [walk ss (step s x)]
    rw [List.dropLast_cons_of_ne_nil (verts_ne_nil _ _), List.cons_append, ← ih]

theorem mem_of_mem_dropLast' {L : List Nat} {a : Nat} (h : a ∈ L.dropLast) : a ∈ L :=
  (List.dropLast_sublist L).subset h

theorem ne_last_of_nodup (ss : List Bool) (x a : Nat) (hnd : (verts ss x).Nodup) (ha : a ∈ (verts ss x).dropLast) :
    a ≠ walk ss x := by
  rw [verts_concat ss x, List.nodup_append] at hnd
  exact hnd.2.2 a ha _ (List.mem_singleton_self _)

theorem walk_mem_verts (ss : List Bool) (x : Nat) : walk ss x ∈ verts ss x := by
  rw [verts_concat ss x]; simp

theorem iterU_mem_rayV (n x i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ n) : iterU i x ∈ rayV n x := by
  induction n generalizing x i with
  | zero => omega
  | succ k ih =>
    show iterU i x ∈ U x :: rayV k (U x)
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    show iterU i' (U x) ∈ U x :: rayV k (U x)
    rcases Nat.eq_zero_or_pos i' with h0 | h0
    · subst h0; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih (U x) i' h0 (by omega))

theorem iterU_zero (x : Nat) : iterU 0 x = x := rfl

theorem pword_length (m w : Nat) : (pword m w).length = m := by simp [pword]

/-- a vertex of the template path is avoided by the down-run (except the landing `y` itself, which is reached only
at the end) -/
theorem path_vertex_avoids (pc : Piece) (hpc : pieceOK pc = true) (s T a τ : Nat)
    (h1 : pc.al * 2 ^ s < T * 2 ^ GRID) (h2 : T * 2 ^ GRID ≤ pc.be * 2 ^ s)
    (ha : a ∈ verts (pword pc.t.m pc.t.w) pc.t.y) (hτ : τ < s) : a ≠ drun τ T := by
  obtain ⟨ht, _, _, _, hP, _⟩ := pieceOK_parts pc hpc
  have hy := tmpl_y pc.t ht
  have hland := piece_lands pc hpc s T h1 h2
  have hlt : drun s T < drun τ T := drun_strict τ s T hτ (by omega)
  have hP' := List.all_eq_true.1 hP a ha
  simp only [Bool.or_eq_true, beq_iff_eq] at hP'
  rcases hP' with hay | hw
  · intro h; omega
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · intro h; omega
    · exact fun h => piece_avoids_v pc hpc s T a τ h1 h2 h0 hw (by omega) h.symm

/-- A pure up-down loop `U^k D^τ` at `w` forces `w ≤ 2(k + (k+τ))^5` (T512Int on `3^k < 2^(k+τ)`). -/
theorem pure_loop (h512 : T512Int) (w k τ : Nat) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (he : drun τ (iterU k w) = w) : w ≤ 2 * (k + (k + τ)) ^ 5 := by
  have hcar := carry_upRun k w
  have hid := carry_id (List.replicate k true) w
  rw [List.length_replicate, ups_replicate_true, walk_replicate_true] at hid
  generalize hC : carry w (List.replicate k true) = C at hcar hid
  generalize hT : iterU k w = T at hid he
  obtain ⟨h1, h2⟩ := (drun_eq_iff τ T w hw).1 he
  have hp : 2 ^ (k + τ) = 2 ^ k * 2 ^ τ := Nat.pow_add 2 k τ
  have hk2 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hup : 3 ^ k * w + C ≤ w * 2 ^ (k + τ) := by
    rw [← hid, hp]
    calc 2 ^ k * T ≤ 2 ^ k * (w * 2 ^ τ) := Nat.mul_le_mul_left _ h2
      _ = w * (2 ^ k * 2 ^ τ) := by ac_rfl
  have hlo : (w - 1) * 2 ^ (k + τ) < 3 ^ k * w + C := by
    rw [← hid, hp]
    have := Nat.mul_lt_mul_of_pos_left h1 hk2
    calc (w - 1) * (2 ^ k * 2 ^ τ) = 2 ^ k * ((w - 1) * 2 ^ τ) := by ac_rfl
      _ < 2 ^ k * T := this
  have hle : 3 ^ k ≤ 2 ^ (k + τ) := by
    have : 3 ^ k * w ≤ 2 ^ (k + τ) * w := by
      calc 3 ^ k * w ≤ 3 ^ k * w + C := Nat.le_add_right _ _
        _ ≤ w * 2 ^ (k + τ) := hup
        _ = 2 ^ (k + τ) * w := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right this hw
  have hlt : 3 ^ k < 2 ^ (k + τ) := Nat.lt_of_le_of_ne hle (three_pow_ne_two_pow k (k + τ) hk)
  have hB := (h512 k (k + τ) (by omega)).1 hlt
  generalize hN : 2 ^ (k + τ) = P at hlo hlt hB
  generalize hQ : 3 ^ k = Q at hcar hlo hlt hB
  have hCQ : C < Q := by omega
  have h3 : (w - 1) * P < (w - 1) * Q + 2 * Q := by
    have : Q * w = (w - 1) * Q + Q := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      simp [Nat.mul_add, Nat.mul_comm]
    omega
  have h4 : (w - 1) * (P - Q) < 2 * Q := by
    rw [Nat.mul_sub]
    have : (w - 1) * Q ≤ (w - 1) * P := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
    omega
  have h5 : (w - 1) * (P - Q) < 2 * (k + (k + τ)) ^ 5 * (P - Q) := by
    calc (w - 1) * (P - Q) < 2 * Q := h4
      _ ≤ 2 * ((k + (k + τ)) ^ 5 * (P - Q)) := Nat.mul_le_mul_left 2 hB
      _ = 2 * (k + (k + τ)) ^ 5 * (P - Q) := by rw [Nat.mul_assoc]
  have h6 := Nat.lt_of_mul_lt_mul_right h5
  omega

/-- the plain construction -/
theorem plain_cycle (h512 : T512Int) (pc : Piece) (hpc : pieceOK pc = true) (l a0 : Nat)
    (hR1 : pc.lo * 3 ^ a0 ≤ 2 ^ PREC * 2 ^ l) (hR2 : 2 ^ PREC * 2 ^ l < pc.hi * 3 ^ a0)
    (hA : pc.j + ups (pword pc.t.m pc.t.w) + pc.t.rho + 1 ≤ a0)
    (hs : a0 + pc.t.m + 1 ≤ l + pc.j + ups (pword pc.t.m pc.t.w))
    (hbig : 64 * l ^ 5 < 2 ^ 101) : ∃ c, IsCycle c l := by
  obtain ⟨ht, _, _, _, _, hray, _, _, _⟩ := pieceOK_parts pc hpc
  obtain ⟨hy, hπ, hP14, hPnd, hule, hUu, hraymask⟩ := tmplOK_parts pc.t ht
  have hu := tmpl_u_pos pc.t ht
  generalize hπdef : pword pc.t.m pc.t.w = π at *
  generalize hAP : ups π = aP at *
  -- the numbers
  obtain ⟨A, hAdef⟩ : ∃ A, a0 = pc.j + aP + pc.t.rho + A := ⟨a0 - (pc.j + aP + pc.t.rho), by omega⟩
  have hA1 : 1 ≤ A := by omega
  obtain ⟨s, hsdef⟩ : ∃ s, l = pc.t.m + pc.t.rho + A + s := ⟨l - (pc.t.m + pc.t.rho + A), by omega⟩
  have hs1 : 1 ≤ s := by omega
  generalize hudef : iterU pc.t.rho pc.t.x = u at *
  have hx : 1 ≤ pc.t.x := by
    rcases Nat.eq_zero_or_pos pc.t.x with h0 | h0
    · exfalso
      have : ∀ n, iterU n 0 = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ k ih => show iterU k (U 0) = 0; exact ih
      rw [h0, this] at hudef; omega
    · exact h0
  let σ := List.replicate (pc.t.rho + A) true
  let T := walk σ pc.t.x
  have hT : T = iterU A u := by
    show walk (List.replicate (pc.t.rho + A) true) pc.t.x = _
    rw [walk_replicate_true, iterU_add, hudef]
  -- landing
  have hcar := carry_upRun A u
  have hT2 : 2 ^ A * T = 3 ^ A * u + carry u (List.replicate A true) := by
    have := carry_id (List.replicate A true) u
    rw [List.length_replicate, ups_replicate_true, walk_replicate_true] at this
    rw [hT]; exact this
  have hC : carry u (List.replicate A true) * 2 ^ EPS ≤ 3 ^ A * (u + 2 ^ (EPS + 1)) := by
    have h3 : carry u (List.replicate A true) ≤ 3 ^ A := Nat.le_trans (Nat.le_add_right _ _) hcar
    calc carry u (List.replicate A true) * 2 ^ EPS ≤ 3 ^ A * 2 ^ EPS := Nat.mul_le_mul_right _ h3
      _ ≤ 3 ^ A * (u + 2 ^ (EPS + 1)) := by
        apply Nat.mul_le_mul_left
        have : 2 ^ EPS ≤ 2 ^ (EPS + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  have hpcl := piece_landing pc hpc A A s _ T l a0 (by rw [hudef]; exact hT2) (by rw [hudef]; exact hC)
    hsdef (by rw [hπdef, hAP]; exact hAdef) hR1 hR2
  obtain ⟨hl1, hl2⟩ := hpcl
  have hland : drun s T = pc.t.y := piece_lands pc hpc s T hl1 hl2
  -- the big lower bound on deep vertices
  have hK0 : 2 ^ 101 ≤ U u := by
    have : 2 * 2 ^ K0 ≤ pc.t.y * 2 ^ K0 := Nat.mul_le_mul_right _ hy
    show 2 ^ 101 ≤ U u
    have e : 2 ^ 101 = 2 * 2 ^ K0 := by rfl
    omega
  have hu14 : 2 ^ 14 ≤ u := by
    have : U u ≤ 2 * u := by unfold U; omega
    have e : (2 : Nat) ^ 101 = 2 ^ 15 * 2 ^ 86 := by rfl
    have : 2 ^ 15 ≤ 2 ^ 101 := Nat.pow_le_pow_right (by decide) (by decide)
    have : (2 : Nat) ^ 15 = 2 * 2 ^ 14 := by rfl
    omega
  have hlen : π.length + σ.length + s = l := by
    rw [← hπdef, pword_length]; simp [σ]; omega
  rw [← hlen]
  have hπnd : (verts π pc.t.y).Nodup := (nodupM_sound _ 0 hPnd).1
  apply cycle_of_parts pc.t.y pc.t.x π σ s hπ hs1 hy hland
  · exact hπnd.sublist (List.dropLast_sublist _)
  · exact nodup_upList _ _ hx
  · -- path vs up-run
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := (mem_upList _ _ _).1 hb
    have haP : a ∈ verts π pc.t.y := mem_of_mem_dropLast' ha
    have ha14 : a < 2 ^ 14 := by
      have := List.all_eq_true.1 hP14 a haP; simpa using this
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; rw [iterU_zero, ← hπ]; exact ne_last_of_nodup π pc.t.y a hπnd ha
    · rcases Nat.lt_or_ge pc.t.rho i with hdeep | hsh
      · have : u < iterU i pc.t.x := by rw [← hudef]; exact iterU_lt _ _ _ hx hdeep
        omega
      · have hmem := iterU_mem_rayV pc.t.rho pc.t.x i h0 hsh
        have hm := List.all_eq_true.1 hraymask _ hmem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
        rcases hm with hb14 | hmask
        · omega
        · have := not_mem_of_mask _ _ hmask
          intro e; subst e; exact this haP
  · -- path vs down-run
    intro a ha τ hτ
    exact path_vertex_avoids pc hpc s T a τ hl1 hl2 (by rw [hπdef]; exact mem_of_mem_dropLast' ha) hτ
  · -- up-run vs down-run
    intro a ha τ hτ
    obtain ⟨i, hi, rfl⟩ := (mem_upList _ _ _).1 ha
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; rw [iterU_zero]
      exact path_vertex_avoids pc hpc s T _ τ hl1 hl2 (by rw [hπdef, ← hπ]; exact walk_mem_verts _ _) hτ
    · rcases Nat.lt_or_ge pc.t.rho i with hdeep | hsh
      · -- deep vertex: a pure up-down loop at w ≥ 2^101 is excluded by `pure_loop`
        intro he
        obtain ⟨k, rfl⟩ : ∃ k, i = pc.t.rho + 1 + k := ⟨i - (pc.t.rho + 1), by omega⟩
        generalize hw : iterU (pc.t.rho + 1 + k) pc.t.x = w at he
        have hwu : w = iterU (1 + k) u := by rw [← hw, Nat.add_assoc, iterU_add, hudef]
        have hw101 : 2 ^ 101 ≤ w := by
          rw [hwu]; have := iterU_mono 1 (1 + k) u (by omega) (by omega)
          exact Nat.le_trans hK0 this
        have hik : pc.t.rho + 1 + k < pc.t.rho + A := by simpa [σ] using hi
        have hrem : A - 1 - k + (1 + k) = A := by omega
        have hTw : iterU (A - 1 - k) w = T := by
          rw [hT, hwu, ← iterU_add, Nat.add_comm, hrem]
        have hloop : drun τ (iterU (A - 1 - k) w) = w := by rw [hTw]; exact he.symm
        have hPL := pure_loop h512 w (A - 1 - k) τ (by omega) (by omega) hloop
        have hnl : A - 1 - k + (A - 1 - k + τ) ≤ 2 * l := by
          have : A - 1 - k + τ ≤ l := by rw [← hlen]; simp [σ]; omega
          omega
        have hb1 : (A - 1 - k + (A - 1 - k + τ)) ^ 5 ≤ (2 * l) ^ 5 := Nat.pow_le_pow_left hnl 5
        have hb3 : 2 * (2 * l) ^ 5 = 64 * l ^ 5 := by
          rw [Nat.mul_pow]; simp only [Nat.pow_succ, Nat.pow_zero]; ac_rfl
        omega
      · have hmem := iterU_mem_rayV pc.t.rho pc.t.x i h0 hsh
        have hw := List.all_eq_true.1 hray _ hmem
        have hpos : 1 ≤ iterU i pc.t.x := Nat.le_trans hx (iterU_ge _ _ hx)
        exact fun h => piece_avoids_v pc hpc s T _ τ hl1 hl2 hpos hw (by omega) h.symm

end Q281L
