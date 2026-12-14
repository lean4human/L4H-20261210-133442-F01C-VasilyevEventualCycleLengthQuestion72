import Q281L.CertSound

/-!
# Q281 round 5: what one checked piece guarantees

Let `u = U^ρ(x)` be the top of the template's shallow ray, and let a walk of `n` steps with `A` up-steps and carry
`C` lead from `u` to a top `T` (`2^n·T = 3^A·u + C`).  If the relative carry is small
(`C·2^EPS ≤ 3^A·(u + 2^(EPS+1))`, i.e. `γ_u ≤ u/2^EPS + 2`), the cycle length is `l = m + ρ + n + s`, the up-count
is `a0 - j`, and `R_l = 2^l/3^a0` lies in the piece's R-interval, then the landing value `Y = T/2^s` lies in the
piece's Y-gap `(al, be]/2^GRID` (`piece_landing`).  Hence the down-run `D^s` from `T` lands on `y`
(`piece_lands`) and meets no vertex whose window the certificate tested (`piece_avoids`).
-/

namespace Q281L

open Q281Gaps

/-- the nine checks of a piece, unpacked -/
theorem pieceOK_parts (pc : Piece) (h : pieceOK pc = true) :
    tmplOK pc.t = true ∧ (pc.t.y - 1) * 2 ^ GRID ≤ pc.al ∧ pc.al < pc.be ∧ pc.be ≤ pc.t.y * 2 ^ GRID ∧
    (verts (pword pc.t.m pc.t.w) pc.t.y).all (fun v => v == pc.t.y || winOK pc.t.y pc.al pc.be v) = true ∧
    (rayV pc.t.rho pc.t.x).all (fun v => winOK pc.t.y pc.al pc.be v) = true ∧
    2 ^ (PREC + pc.t.m + pc.t.rho + GRID) *
        (iterU pc.t.rho pc.t.x * (2 ^ EPS + 1) + 2 ^ (EPS + 1)) ≤
      pc.lo * 2 ^ EPS * 3 ^ (pc.j + ups (pword pc.t.m pc.t.w) + pc.t.rho) * pc.be ∧
    pc.hi * 3 ^ (pc.j + ups (pword pc.t.m pc.t.w) + pc.t.rho) * pc.al ≤
      2 ^ (PREC + pc.t.m + pc.t.rho + GRID) * iterU pc.t.rho pc.t.x ∧
    pc.lo < pc.hi := by
  unfold pieceOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- the seven checks of a template, unpacked -/
theorem tmplOK_parts (t : Tmpl) (h : tmplOK t = true) :
    2 ≤ t.y ∧ walk (pword t.m t.w) t.y = t.x ∧
    (verts (pword t.m t.w) t.y).all (fun p => p < 2 ^ 14) = true ∧
    nodupM (verts (pword t.m t.w) t.y) 0 = true ∧
    iterU t.rho t.x ≤ t.y * 2 ^ K0 ∧ t.y * 2 ^ K0 < U (iterU t.rho t.x) ∧
    (rayV t.rho t.x).all (fun r => 2 ^ 14 ≤ r || Nat.beq ((maskOf (verts (pword t.m t.w) t.y) >>> r) % 2) 0)
      = true := by
  unfold tmplOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem tmpl_u_pos (t : Tmpl) (h : tmplOK t = true) : 0 < iterU t.rho t.x := by
  have h6 := (tmplOK_parts t h).2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos (iterU t.rho t.x) with h0 | h0
  · rw [h0] at h6; simp [U] at h6
  · exact h0

theorem tmpl_y (t : Tmpl) (h : tmplOK t = true) : 2 ≤ t.y := (tmplOK_parts t h).1

/-- the landing value of the down-run lies in the piece's Y-gap -/
theorem piece_landing (pc : Piece) (hpc : pieceOK pc = true) (n A s C T l a0 : Nat)
    (hT : 2 ^ n * T = 3 ^ A * iterU pc.t.rho pc.t.x + C)
    (hC : C * 2 ^ EPS ≤ 3 ^ A * (iterU pc.t.rho pc.t.x + 2 ^ (EPS + 1)))
    (hl : l = pc.t.m + pc.t.rho + n + s)
    (ha : a0 = pc.j + ups (pword pc.t.m pc.t.w) + pc.t.rho + A)
    (hR1 : pc.lo * 3 ^ a0 ≤ 2 ^ PREC * 2 ^ l) (hR2 : 2 ^ PREC * 2 ^ l < pc.hi * 3 ^ a0) :
    pc.al * 2 ^ s < T * 2 ^ GRID ∧ T * 2 ^ GRID ≤ pc.be * 2 ^ s := by
  obtain ⟨ht, _, _, _, _, _, hup, hlow, _⟩ := pieceOK_parts pc hpc
  have hu := tmpl_u_pos pc.t ht
  have hlo : 0 < pc.lo := by
    rcases Nat.eq_zero_or_pos pc.lo with h0 | h0
    · exfalso; rw [h0] at hup; simp only [Nat.zero_mul] at hup
      have h1 : 0 < 2 ^ (EPS + 1) := Nat.pow_pos (by decide)
      have : 0 < 2 ^ (PREC + pc.t.m + pc.t.rho + GRID) *
          (iterU pc.t.rho pc.t.x * (2 ^ EPS + 1) + 2 ^ (EPS + 1)) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      omega
    · exact h0
  generalize iterU pc.t.rho pc.t.x = u at hT hC hup hlow hu
  generalize ups (pword pc.t.m pc.t.w) = aP at ha hup hlow
  generalize hE : 3 ^ (pc.j + aP + pc.t.rho) = E3 at hup hlow
  have hE3 : 3 ^ a0 = E3 * 3 ^ A := by rw [ha, Nat.pow_add, hE]
  have h2l : 2 ^ l = 2 ^ pc.t.m * 2 ^ pc.t.rho * 2 ^ n * 2 ^ s := by
    rw [hl, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  have hS : 2 ^ (PREC + pc.t.m + pc.t.rho + GRID) = 2 ^ PREC * 2 ^ pc.t.m * 2 ^ pc.t.rho * 2 ^ GRID := by
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
  rw [hS] at hup hlow
  rw [hE3] at hR1 hR2
  rw [h2l] at hR1 hR2
  generalize 2 ^ pc.t.m = M at hup hlow hR1 hR2
  generalize 2 ^ pc.t.rho = P at hup hlow hR1 hR2
  have hn : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hs : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hG : 0 < 2 ^ GRID := Nat.pow_pos (by decide)
  have hEPS : 0 < 2 ^ EPS := Nat.pow_pos (by decide)
  generalize 2 ^ n = N2 at hT hR1 hR2 hn
  generalize 2 ^ s = S2 at hR1 hR2 hs ⊢
  generalize 2 ^ GRID = G at hup hlow hG ⊢
  generalize 2 ^ PREC = Q at hup hlow hR1 hR2
  generalize 3 ^ A = A3 at hT hC hE3 hR1 hR2
  generalize 2 ^ (EPS + 1) = E1 at hC hup
  generalize 2 ^ EPS = Ee at hC hup hEPS
  constructor
  · -- lower bound
    have hpos : 0 < N2 * E3 * pc.hi := by
      have : 0 < pc.hi := by
        rcases Nat.eq_zero_or_pos pc.hi with h0 | h0
        · rw [h0] at hR2; simp at hR2
        · exact h0
      have hE3p : 0 < E3 := by rw [← hE]; exact Nat.pow_pos (by decide)
      exact Nat.mul_pos (Nat.mul_pos hn hE3p) this
    apply Nat.lt_of_mul_lt_mul_right (a := N2 * E3 * pc.hi)
    calc pc.al * S2 * (N2 * E3 * pc.hi) = (pc.hi * E3 * pc.al) * (N2 * S2) := by
          ac_rfl
      _ ≤ (Q * M * P * G * u) * (N2 * S2) := Nat.mul_le_mul_right _ hlow
      _ = G * u * (Q * (M * P * N2 * S2)) := by
          ac_rfl
      _ < G * u * (pc.hi * (E3 * A3)) := by
          apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos hG hu)
          simpa [Nat.mul_assoc] using hR2
      _ = G * E3 * pc.hi * (A3 * u) := by
          ac_rfl
      _ ≤ G * E3 * pc.hi * (A3 * u + C) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = T * G * (N2 * E3 * pc.hi) := by
          rw [← hT]; ac_rfl
  · -- upper bound
    have hE3p : 0 < E3 := by rw [← hE]; exact Nat.pow_pos (by decide)
    have hpos : 0 < N2 * Ee * pc.lo * E3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn hEPS) hlo) hE3p
    apply Nat.le_of_mul_le_mul_right (c := N2 * Ee * pc.lo * E3) _ hpos
    have hTE : N2 * T * Ee ≤ A3 * (u * (Ee + 1) + E1) := by
      calc N2 * T * Ee = A3 * u * Ee + C * Ee := by rw [hT, Nat.add_mul]
        _ ≤ A3 * u * Ee + A3 * (u + E1) := Nat.add_le_add_left hC _
        _ = A3 * (u * (Ee + 1) + E1) := by
          grind
    calc T * G * (N2 * Ee * pc.lo * E3) = G * pc.lo * E3 * (N2 * T * Ee) := by
          ac_rfl
      _ ≤ G * pc.lo * E3 * (A3 * (u * (Ee + 1) + E1)) := Nat.mul_le_mul_left _ hTE
      _ = G * (u * (Ee + 1) + E1) * (pc.lo * (E3 * A3)) := by
          ac_rfl
      _ ≤ G * (u * (Ee + 1) + E1) * (Q * (M * P * N2 * S2)) :=
          Nat.mul_le_mul_left _ (by simpa [Nat.mul_assoc] using hR1)
      _ = (Q * M * P * G * (u * (Ee + 1) + E1)) * (N2 * S2) := by
          ac_rfl
      _ ≤ (pc.lo * Ee * E3 * pc.be) * (N2 * S2) := Nat.mul_le_mul_right _ hup
      _ = pc.be * S2 * (N2 * Ee * pc.lo * E3) := by
          ac_rfl

/-- the down-run lands on `y` -/
theorem piece_lands (pc : Piece) (hpc : pieceOK pc = true) (s T : Nat)
    (h1 : pc.al * 2 ^ s < T * 2 ^ GRID) (h2 : T * 2 ^ GRID ≤ pc.be * 2 ^ s) : drun s T = pc.t.y := by
  obtain ⟨ht, hal, _, hbe, _⟩ := pieceOK_parts pc hpc
  have hy := tmpl_y pc.t ht
  rw [drun_eq_iff s T pc.t.y (by omega)]
  have hG : 0 < 2 ^ GRID := Nat.pow_pos (by decide)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ GRID)
    calc (pc.t.y - 1) * 2 ^ s * 2 ^ GRID = ((pc.t.y - 1) * 2 ^ GRID) * 2 ^ s := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s), ← Nat.mul_assoc]
      _ ≤ pc.al * 2 ^ s := Nat.mul_le_mul_right _ hal
      _ < T * 2 ^ GRID := h1
  · apply Nat.le_of_mul_le_mul_right (c := 2 ^ GRID) _ hG
    calc T * 2 ^ GRID ≤ pc.be * 2 ^ s := h2
      _ ≤ (pc.t.y * 2 ^ GRID) * 2 ^ s := Nat.mul_le_mul_right _ hbe
      _ = pc.t.y * 2 ^ s * 2 ^ GRID := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ GRID), ← Nat.mul_assoc]

/-- a vertex whose window the certificate tested is not on the down-run (strictly above the landing) -/
theorem piece_avoids_v (pc : Piece) (hpc : pieceOK pc = true) (s T v τ : Nat)
    (h1 : pc.al * 2 ^ s < T * 2 ^ GRID) (h2 : T * 2 ^ GRID ≤ pc.be * 2 ^ s)
    (hv : 1 ≤ v) (hw : winOK pc.t.y pc.al pc.be v = true) (hτ : τ ≤ s) : drun τ T ≠ v := by
  intro hd
  obtain ⟨ht, _, _, _, _⟩ := pieceOK_parts pc hpc
  have hy := tmpl_y pc.t ht
  have hland := piece_lands pc hpc s T h1 h2
  rw [drun_eq_iff s T pc.t.y (by omega)] at hland
  rw [drun_eq_iff τ T v hv] at hd
  obtain ⟨hl1, hl2⟩ := hland
  obtain ⟨hd1, hd2⟩ := hd
  obtain ⟨k, rfl⟩ : ∃ k, s = τ + k := ⟨s - τ, by omega⟩
  rw [Nat.pow_add] at hl1 hl2 h1 h2
  have hτp : 0 < 2 ^ τ := Nat.pow_pos (by decide)
  -- (y-1)·2^k < v ≤ y·2^k
  have hk1 : (pc.t.y - 1) * 2 ^ k < v := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ τ)
    calc 2 ^ τ * ((pc.t.y - 1) * 2 ^ k) = (pc.t.y - 1) * (2 ^ τ * 2 ^ k) := by
          rw [Nat.mul_left_comm]
      _ < T := hl1
      _ ≤ v * 2 ^ τ := hd2
      _ = 2 ^ τ * v := Nat.mul_comm _ _
  have hk2 : v ≤ pc.t.y * 2 ^ k := by
    have : (v - 1) * 2 ^ τ < pc.t.y * (2 ^ τ * 2 ^ k) := Nat.lt_of_lt_of_le hd1 hl2
    have : (v - 1) < pc.t.y * 2 ^ k := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ τ)
      calc (v - 1) * 2 ^ τ < pc.t.y * (2 ^ τ * 2 ^ k) := this
        _ = pc.t.y * 2 ^ k * 2 ^ τ := by
          rw [Nat.mul_comm (2 ^ τ), Nat.mul_assoc]
    omega
  obtain ⟨hkG, hcase⟩ := winOK_sound pc.t.y pc.al pc.be v k hy hw hk1 hk2
  have hGk : 2 ^ GRID = 2 ^ (GRID - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rcases hcase with hc | hc
  · -- T·2^G ≤ v·2^τ·2^G = v·2^(G-k)·2^(τ+k) ≤ al·2^(τ+k) < T·2^G
    have : T * 2 ^ GRID ≤ pc.al * (2 ^ τ * 2 ^ k) :=
      calc T * 2 ^ GRID ≤ (v * 2 ^ τ) * 2 ^ GRID := Nat.mul_le_mul_right _ hd2
        _ = (v * 2 ^ (GRID - k)) * (2 ^ τ * 2 ^ k) := by
          rw [hGk]; ac_rfl
        _ ≤ pc.al * (2 ^ τ * 2 ^ k) := Nat.mul_le_mul_right _ hc
    omega
  · have : pc.be * (2 ^ τ * 2 ^ k) ≤ (v - 1) * 2 ^ τ * 2 ^ GRID :=
      calc pc.be * (2 ^ τ * 2 ^ k) ≤ ((v - 1) * 2 ^ (GRID - k)) * (2 ^ τ * 2 ^ k) :=
            Nat.mul_le_mul_right _ hc
        _ = (v - 1) * 2 ^ τ * 2 ^ GRID := by
          rw [hGk]; ac_rfl
    have h3 : (v - 1) * 2 ^ τ * 2 ^ GRID < T * 2 ^ GRID := Nat.mul_lt_mul_of_pos_right hd1 (Nat.pow_pos (by decide))
    omega

end Q281L
