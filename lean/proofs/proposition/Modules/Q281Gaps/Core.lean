/-
Q281 (Vasilyev 7.2), round 3: kernel-checked absence of simple cycles of given lengths in the up-down graph
U(x) = ⌈3x/2⌉ = (3x+1)/2, D(x) = ⌈x/2⌉ = (x+1)/2 on the natural numbers.  Core Lean only.

`Cert.sound` is the soundness theorem of a multiplicative LP-duality certificate (NOTE §3, Theorem T18907):
along a simple cycle c of length l ≥ 3 every step v → w has gain 2w/(m v) ≥ 1 (m = 3 for U, 1 for D) and the
gains multiply to 2^l/3^a ≥ 2^l/3^a0 with a0 = ⌊l log₃ 2⌋.  A certificate bounds every gain by
(mn/md)·(Y(v)/Q)·(P(w)/P(v))·(cut factors); multiplying around the cycle, the weights P cancel, the cut factors
multiply to at most 1 (a simple cycle longer than |S| that enters S at k leaves S from S∖k), and the vertex
multipliers multiply to at most the product of the listed ones.  The checks are Boolean functions evaluated by
`decide +kernel` in the per-length files.  `BT.sound` combines the leaves of a branch tree on vertex membership.
-/
namespace Q281Gaps

/-- product of f 0 * ... * f (n-1) -/
def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodTo f n * f n

/-- number of i < n with p i -/
def countTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTo p n + (if p n then 1 else 0)

theorem prodTo_mul (f g : Nat → Nat) (n : Nat) :
    prodTo (fun i => f i * g i) n = prodTo f n * prodTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodTo, ih]; grind

theorem prodTo_le (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i ≤ g i) :
    prodTo f n ≤ prodTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [prodTo]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem prodTo_pos (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → 0 < f i) : 0 < prodTo f n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => simp only [prodTo]; exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem prodTo_const (x n : Nat) : prodTo (fun _ => x) n = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodTo, ih, Nat.pow_succ]

theorem prodTo_shift_aux (h : Nat → Nat) (n : Nat) :
    prodTo (fun i => h (i + 1)) n * h 0 = prodTo h n * h n := by
  induction n with
  | zero => simp [prodTo]
  | succ n ih =>
    simp only [prodTo]
    rw [Nat.mul_right_comm, ih]

theorem prodTo_shift (h : Nat → Nat) (n : Nat) (hn : h n = h 0) (h0 : 0 < h 0) :
    prodTo (fun i => h (i + 1)) n = prodTo h n := by
  have := prodTo_shift_aux h n
  rw [hn] at this
  exact Nat.eq_of_mul_eq_mul_right h0 this

theorem prodTo_ite (p : Nat → Bool) (x n : Nat) :
    prodTo (fun i => if p i then x else 1) n = x ^ countTo p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodTo, countTo, ih]
    cases p n <;> simp [Nat.pow_succ]

theorem prodTo_ite2 (p q : Nat → Bool) (x y n : Nat) :
    prodTo (fun i => if p i then x else if q i then y else 1) n
      = x ^ countTo p n * y ^ countTo (fun i => !p i && q i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodTo, countTo, ih]
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;>
    simp [hp, hq, Nat.pow_succ] <;> grind

/-- changing f at one index i0 < n -/
theorem prodTo_change (f g : Nat → Nat) (n i0 : Nat) (hi0 : i0 < n)
    (hfg : ∀ i, i < n → i ≠ i0 → f i = g i) :
    prodTo f n * g i0 = prodTo g n * f i0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prodTo]
    by_cases h : i0 = n
    · subst h
      have : prodTo f i0 = prodTo g i0 := by
        clear ih
        have key : ∀ m, m ≤ i0 → prodTo f m = prodTo g m := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm => simp only [prodTo]; rw [ihm (by omega), hfg m (by omega) (by omega)]
        exact key i0 (Nat.le_refl _)
      rw [this]; grind
    · rw [hfg n (by omega) (fun e => h e.symm)]
      have := ih (by omega) (fun i hi hne => hfg i (by omega) hne)
      grind

theorem prodTo_congr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    prodTo f n = prodTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prodTo]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]


/-! ## The up-down graph and simple cycles -/

def U (x : Nat) : Nat := (3 * x + 1) / 2
def D (x : Nat) : Nat := (x + 1) / 2

/-- `c` traces a simple cycle of length `l`: it is `l`-periodic, every step is an up-step `U` or a down-step `D`,
and the vertices `c 0, …, c (l-1)` are distinct. -/
structure IsCycle (c : Nat → Nat) (l : Nat) : Prop where
  per : ∀ i, c (i + l) = c i
  step : ∀ i, c (i + 1) = U (c i) ∨ c (i + 1) = D (c i)
  inj : ∀ i j, i < l → j < l → c i = c j → i = j

theorem IsCycle.add_mul {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (j q : Nat) : c (j + l * q) = c j := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hc.per, ih]

theorem IsCycle.mod {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (i : Nat) : c (i % l) = c i := by
  have h := hc.add_mul (i % l) (i / l)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem mod_add_ne (l i t : Nat) (h0 : 0 < t) (ht : t < l) : (i + t) % l ≠ i % l := by
  have hl : 0 < l := by omega
  have hr : i % l < l := Nat.mod_lt _ hl
  rw [← Nat.mod_add_mod]
  intro h
  by_cases hs : i % l + t < l
  · rw [Nat.mod_eq_of_lt hs] at h; omega
  · have h2 : i % l + t - l < l := by omega
    have h3 : (i % l + t) % l = i % l + t - l := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
    rw [h3] at h; omega

theorem IsCycle.ne {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (i t : Nat) (h0 : 0 < t) (ht : t < l) :
    c (i + t) ≠ c i := by
  intro h
  have hl : 0 < l := by omega
  rw [← hc.mod (i + t), ← hc.mod i] at h
  exact mod_add_ne l i t h0 ht (hc.inj _ _ (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) h)

theorem IsCycle.ne_zero {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 2 ≤ l) (i : Nat) : c i ≠ 0 := by
  intro h
  have hs := hc.step i
  rw [h] at hs
  have h1 : c (i + 1) = 0 := by unfold U D at hs; omega
  exact hc.ne i 1 (by omega) (by omega) (by rw [h1, h])

theorem IsCycle.ne_one {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 3 ≤ l) (i : Nat) : c i ≠ 1 := by
  intro h
  -- the successor of 1 is 2
  have hs := hc.step i
  rw [h] at hs
  have hne : c (i + 1) ≠ c i := hc.ne i 1 (by omega) (by omega)
  have h2 : c (i + 1) = 2 := by unfold U D at hs; rw [h] at hne; omega
  -- the predecessor of 1 is 2
  have hp := hc.step (i + (l - 1))
  have e1 : i + (l - 1) + 1 = i + l := by omega
  rw [e1, hc.per, h] at hp
  have hne' : c (i + (l - 1)) ≠ c i := hc.ne i (l - 1) (by omega) (by omega)
  rw [h] at hne'
  have hz := hc.ne_zero (by omega) (i + (l - 1))
  have h2' : c (i + (l - 1)) = 2 := by unfold U D at hp; omega
  have := hc.ne (i + 1) (l - 2) (by omega) (by omega)
  have e2 : i + 1 + (l - 2) = i + (l - 1) := by omega
  rw [e2, h2', h2] at this
  exact this rfl

theorem IsCycle.two_le {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 3 ≤ l) (i : Nat) : 2 ≤ c i := by
  have := hc.ne_zero (by omega) i
  have := hc.ne_one hl i
  omega

theorem IsCycle.no32 {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 3 ≤ l) (i : Nat) :
    ¬ (c i = 3 ∧ c (i + 1) = 2) := by
  intro ⟨h3, h2⟩
  have hs := hc.step (i + 1)
  rw [h2] at hs
  have h1 := hc.ne_one hl (i + 1 + 1)
  have hne := hc.ne i 2 (by omega) (by omega)
  rw [h3] at hne
  have e : i + 1 + 1 = i + 2 := by omega
  rw [e] at hs h1
  unfold U D at hs; omega

theorem IsCycle.no53 {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 3 ≤ l) (i : Nat) :
    ¬ (c i = 5 ∧ c (i + 1) = 3) := by
  intro ⟨h5, h3⟩
  have hs := hc.step (i + 1)
  rw [h3] at hs
  have hne := hc.ne i 2 (by omega) (by omega)
  rw [h5] at hne
  have e : i + 1 + 1 = i + 2 := by omega
  rw [e] at hs
  have h32 := hc.no32 hl (i + 1)
  rw [h3, e] at h32
  unfold U D at hs; omega

/-- along a step, `m · v ≤ 2 · w` where `m = 3` for an up-step and `1` for a down-step -/
def mult (c : Nat → Nat) (i : Nat) : Nat := if c (i + 1) = U (c i) then 3 else 1

theorem IsCycle.step_le {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (i : Nat) :
    mult c i * c i ≤ 2 * c (i + 1) := by
  unfold mult
  rcases hc.step i with h | h
  · rw [if_pos h, h]; unfold U; omega
  · by_cases hu : c (i + 1) = U (c i)
    · rw [if_pos hu, hu]; unfold U; omega
    · rw [if_neg hu, h]; unfold D; omega


/-! ## Counting lemmas -/

theorem countTo_zero_of (p : Nat → Bool) (n : Nat) (h : ∀ i, i < n → p i = false) : countTo p n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countTo, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem countTo_le_one (p : Nat → Bool) (n : Nat)
    (h : ∀ i j, i < n → j < n → p i = true → p j = true → i = j) : countTo p n ≤ 1 := by
  induction n with
  | zero => simp [countTo]
  | succ n ih =>
    simp only [countTo]
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp
    · have : countTo p n = 0 := countTo_zero_of p n (fun i hi => by
        rcases Bool.eq_false_or_eq_true (p i) with hq | hq
        · have := h i n (by omega) (by omega) hq hp; omega
        · exact hq)
      rw [this, hp]; simp
    · rw [hp]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih (fun i j hi hj => h i j (by omega) (by omega))

theorem exists_of_countTo_pos (p : Nat → Bool) (n : Nat) (h : 0 < countTo p n) : ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [countTo] at h
  | succ n ih =>
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp
    · exact ⟨n, by omega, hp⟩
    · simp only [countTo, hp, Bool.false_eq_true, ite_false, Nat.add_zero] at h
      obtain ⟨i, hi, hpi⟩ := ih h
      exact ⟨i, by omega, hpi⟩

theorem countTo_pos_of (p : Nat → Bool) (n j : Nat) (hj : j < n) (h : p j = true) : 1 ≤ countTo p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [countTo]
    by_cases e : j = n
    · subst e; rw [h]; simp
    · have := ih (by omega); omega

/-- pigeonhole: an injective sequence of length `n` with values in `S` has `n ≤ |S|` -/
theorem pigeon (f : Nat → Nat) : ∀ (n : Nat) (S : List Nat), (∀ i j, i < n → j < n → f i = f j → i = j) →
    (∀ i, i < n → f i ∈ S) → n ≤ S.length := by
  intro n
  induction n with
  | zero => intros; exact Nat.zero_le _
  | succ n ih =>
    intro S hinj hS
    have hn : f n ∈ S := hS n (by omega)
    have hlen := List.length_erase_of_mem hn
    have hpos := List.length_pos_of_mem hn
    have := ih (S.erase (f n)) (fun i j hi hj e => hinj i j (by omega) (by omega) e)
      (fun i hi => (List.mem_erase_of_ne (fun e => by have := hinj i n (by omega) (by omega) e; omega)).2
        (hS i (by omega)))
    omega

/-! ## Subtour cuts: along a simple cycle longer than `|S|`, entries `k → S` are matched by exits `S∖k → outside` -/

def plusB (S : List Nat) (k v w : Nat) : Bool := v == k && S.contains w
def minusB (S : List Nat) (k v w : Nat) : Bool := S.contains v && v != k && !S.contains w

/-- if `c (i0+1) ∈ S` and `c (i0+t) ∉ S` then the cycle leaves `S` at some `i0+s` with `1 ≤ s < t` -/
theorem exit_between (c : Nat → Nat) (S : List Nat) (i0 : Nat) (h1 : c (i0 + 1) ∈ S) :
    ∀ t, 1 ≤ t → c (i0 + t) ∉ S → ∃ s, 1 ≤ s ∧ s < t ∧ c (i0 + s) ∈ S ∧ c (i0 + s + 1) ∉ S := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ hout
    by_cases ht : t = 0
    · subst ht; exact absurd h1 hout
    · by_cases hin : c (i0 + t) ∈ S
      · exact ⟨t, by omega, by omega, hin, by rw [Nat.add_assoc]; exact hout⟩
      · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih (by omega) hin
        exact ⟨s, hs1, by omega, hs3, hs4⟩

theorem cut_count {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 0 < l) (S : List Nat) (k : Nat)
    (hS : S.length < l) :
    countTo (fun i => plusB S k (c i) (c (i + 1))) l ≤ countTo (fun i => minusB S k (c i) (c (i + 1))) l := by
  have hle : countTo (fun i => plusB S k (c i) (c (i + 1))) l ≤ 1 := by
    apply countTo_le_one
    intro i j hi hj hpi hpj
    simp only [plusB, Bool.and_eq_true, beq_iff_eq] at hpi hpj
    exact hc.inj i j hi hj (by rw [hpi.1, hpj.1])
  rcases Nat.eq_zero_or_pos (countTo (fun i => plusB S k (c i) (c (i + 1))) l) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨i0, hi0, hp⟩ := exists_of_countTo_pos _ _ hpos
    simp only [plusB, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hp
    -- some vertex of the cycle lies outside S
    have hout : ∃ i, i < l ∧ c i ∉ S := by
      apply Classical.byContradiction
      intro hno
      have := pigeon c l S hc.inj (fun i hi => Classical.byContradiction (fun hn => hno ⟨i, hi, hn⟩))
      omega
    obtain ⟨i, hi, hci⟩ := hout
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ : ∃ s, 1 ≤ s ∧ s < l ∧ c (i0 + s) ∈ S ∧ c (i0 + s + 1) ∉ S := by
      by_cases hlt : i0 < i
      · have e : i0 + (i - i0) = i := by omega
        obtain ⟨s, h1, h2, h3, h4⟩ := exit_between c S i0 hp.2 (i - i0) (by omega) (by rw [e]; exact hci)
        exact ⟨s, h1, by omega, h3, h4⟩
      · have e : i0 + (i + l - i0) = i + l := by omega
        obtain ⟨s, h1, h2, h3, h4⟩ := exit_between c S i0 hp.2 (i + l - i0) (by omega)
          (by rw [e, hc.per]; exact hci)
        exact ⟨s, h1, by omega, h3, h4⟩
    have hne : c (i0 + s) ≠ k := by rw [← hp.1]; exact hc.ne i0 s hs1 hs2
    have hj : (i0 + s) % l < l := Nat.mod_lt _ hl
    have hcj : c ((i0 + s) % l) = c (i0 + s) := hc.mod _
    have hcj1 : c ((i0 + s) % l + 1) = c (i0 + s + 1) := by
      rw [← hc.mod ((i0 + s) % l + 1), Nat.mod_add_mod, hc.mod]
    have := countTo_pos_of (fun i => minusB S k (c i) (c (i + 1))) l _ hj (by
      have a1 : S.contains (c (i0 + s)) = true := List.contains_iff_mem.2 hs3
      have a2 : S.contains (c (i0 + s + 1)) = false := by
        rcases Bool.eq_false_or_eq_true (S.contains (c (i0 + s + 1))) with h | h
        · exact absurd (List.contains_iff_mem.1 h) hs4
        · exact h
      have a3 : (c (i0 + s) != k) = true := bne_iff_ne.2 hne
      simp only [minusB, hcj, hcj1, a1, a2, a3]; rfl)
    omega


/-! ## Products over the cycle -/

theorem prodTo_iteP (p : Nat → Prop) [DecidablePred p] (x n : Nat) :
    prodTo (fun i => if p i then x else 1) n = x ^ countTo (fun i => decide (p i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prodTo, countTo, ih]
    by_cases h : p n <;> simp [h, Nat.pow_succ]

theorem countTo_congr (p q : Nat → Bool) (n : Nat) (h : ∀ i, i < n → p i = q i) : countTo p n = countTo q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countTo]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem pow_swap (ld ln a b : Nat) (h : ld ≤ ln) (hab : a ≤ b) : ln ^ a * ld ^ b ≤ ld ^ a * ln ^ b := by
  obtain ⟨r, rfl⟩ : ∃ r, b = a + r := ⟨b - a, by omega⟩
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (ln ^ a) (ld ^ a)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h r)

structure Cut where
  S : List Nat
  k : Nat
  ln : Nat
  ld : Nat

def Cut.fL (ct : Cut) (v w : Nat) : Nat :=
  if plusB ct.S ct.k v w then ct.ld else if minusB ct.S ct.k v w then ct.ln else 1
def Cut.fR (ct : Cut) (v w : Nat) : Nat :=
  if plusB ct.S ct.k v w then ct.ln else if minusB ct.S ct.k v w then ct.ld else 1

def cutsL : List Cut → Nat → Nat → Nat
  | [], _, _ => 1
  | ct :: cs, v, w => ct.fL v w * cutsL cs v w
def cutsR : List Cut → Nat → Nat → Nat
  | [], _, _ => 1
  | ct :: cs, v, w => ct.fR v w * cutsR cs v w

theorem not_plus_of_minus (S : List Nat) (k v w : Nat) (h : minusB S k v w = true) : plusB S k v w = false := by
  simp only [minusB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  simp only [plusB, beq_eq_false_iff_ne.2 h.1.2, Bool.false_and]

theorem cut_prod_le {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 0 < l) (ct : Cut)
    (hS : ct.S.length < l) (hld : ct.ld ≤ ct.ln) :
    prodTo (fun i => ct.fR (c i) (c (i + 1))) l ≤ prodTo (fun i => ct.fL (c i) (c (i + 1))) l := by
  have hcnt := cut_count hc hl ct.S ct.k hS
  have e1 : prodTo (fun i => ct.fL (c i) (c (i + 1))) l
      = ct.ld ^ countTo (fun i => plusB ct.S ct.k (c i) (c (i + 1))) l
        * ct.ln ^ countTo (fun i => minusB ct.S ct.k (c i) (c (i + 1))) l := by
    rw [show (fun i => ct.fL (c i) (c (i + 1))) = (fun i => if plusB ct.S ct.k (c i) (c (i + 1)) then ct.ld
        else if minusB ct.S ct.k (c i) (c (i + 1)) then ct.ln else 1) from rfl, prodTo_ite2]
    congr 2
    apply countTo_congr
    intro i _
    rcases Bool.eq_false_or_eq_true (minusB ct.S ct.k (c i) (c (i + 1))) with h | h
    · rw [not_plus_of_minus _ _ _ _ h, h]; rfl
    · rw [h]; simp
  have e2 : prodTo (fun i => ct.fR (c i) (c (i + 1))) l
      = ct.ln ^ countTo (fun i => plusB ct.S ct.k (c i) (c (i + 1))) l
        * ct.ld ^ countTo (fun i => minusB ct.S ct.k (c i) (c (i + 1))) l := by
    rw [show (fun i => ct.fR (c i) (c (i + 1))) = (fun i => if plusB ct.S ct.k (c i) (c (i + 1)) then ct.ln
        else if minusB ct.S ct.k (c i) (c (i + 1)) then ct.ld else 1) from rfl, prodTo_ite2]
    congr 2
    apply countTo_congr
    intro i _
    rcases Bool.eq_false_or_eq_true (minusB ct.S ct.k (c i) (c (i + 1))) with h | h
    · rw [not_plus_of_minus _ _ _ _ h, h]; rfl
    · rw [h]; simp
  rw [e1, e2]
  exact pow_swap _ _ _ _ hld hcnt

theorem cuts_prod_le {c : Nat → Nat} {l : Nat} (hc : IsCycle c l) (hl : 0 < l) :
    ∀ cs : List Cut, (∀ ct ∈ cs, ct.S.length < l ∧ ct.ld ≤ ct.ln) →
    prodTo (fun i => cutsR cs (c i) (c (i + 1))) l ≤ prodTo (fun i => cutsL cs (c i) (c (i + 1))) l := by
  intro cs
  induction cs with
  | nil => intro _; exact Nat.le_refl _
  | cons ct cs ih =>
    intro h
    simp only [cutsL, cutsR]
    rw [prodTo_mul (fun i => ct.fR (c i) (c (i + 1))) (fun i => cutsR cs (c i) (c (i + 1))),
      prodTo_mul (fun i => ct.fL (c i) (c (i + 1))) (fun i => cutsL cs (c i) (c (i + 1)))]
    have h1 := h ct (List.mem_cons_self ..)
    exact Nat.mul_le_mul (cut_prod_le hc hl ct h1.1 h1.2)
      (ih (fun ct' hct' => h ct' (List.mem_cons_of_mem _ hct')))

theorem cutsL_pos (cs : List Cut) (h : ∀ ct ∈ cs, 0 < ct.ld ∧ ct.ld ≤ ct.ln) (v w : Nat) : 0 < cutsL cs v w := by
  induction cs with
  | nil => exact Nat.one_pos
  | cons ct cs ih =>
    simp only [cutsL]
    have h1 := h ct (List.mem_cons_self ..)
    apply Nat.mul_pos
    · unfold Cut.fL; split
      · exact h1.1
      · split
        · omega
        · exact Nat.one_pos
    · exact ih (fun ct' hct' => h ct' (List.mem_cons_of_mem _ hct'))


/-! ## Vertex weights: a binary trie with a default value, and the multiplier list -/

inductive T where
  | leaf : T
  | node : Nat → T → T → T

def T.get : T → Nat → Nat → Nat
  | .leaf, _, d => d
  | .node x l r, v, d => if v ≤ 1 then x else if v % 2 = 0 then T.get l (v / 2) d else T.get r (v / 2) d

def T.allPos : T → Bool
  | .leaf => true
  | .node x l r => decide (0 < x) && T.allPos l && T.allPos r

theorem T.get_pos (t : T) (d : Nat) (ht : t.allPos = true) (hd : 0 < d) : ∀ v, 0 < t.get v d := by
  induction t with
  | leaf => intro v; exact hd
  | node x l r ihl ihr =>
    intro v
    simp only [T.allPos, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [T.get]
    split
    · exact ht.1.1
    · split
      · exact ihl ht.1.2 _
      · exact ihr ht.2 _

def ylook : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, d => d
  | (a, b) :: t, v, d => if v = a then b else ylook t v d

def keyFree : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (b, _) :: t, a => (b != a) && keyFree t a

def nodupKeys : List (Nat × Nat) → Bool
  | [] => true
  | (a, _) :: t => keyFree t a && nodupKeys t

def prodSnd : List (Nat × Nat) → Nat
  | [] => 1
  | (_, b) :: t => b * prodSnd t

theorem ylook_free (t : List (Nat × Nat)) (a d : Nat) (h : keyFree t a = true) : ylook t a d = d := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨b, y⟩ := p
    simp only [keyFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [ylook]
    rw [if_neg (fun e => h.1 e.symm)]
    exact ih h.2

theorem ylook_big (t : List (Nat × Nat)) (M v d : Nat) (h : ∀ p ∈ t, p.1 ≤ M) (hv : M < v) : ylook t v d = d := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨b, y⟩ := p
    simp only [ylook]
    have hb := h (b, y) (List.mem_cons_self ..)
    rw [if_neg (fun e => by simp at hb; omega)]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- the multipliers of the vertices on a simple cycle multiply to at most the product of all listed multipliers,
provided each listed multiplier below the default `Q` belongs to a vertex that the cycle visits -/
theorem ylemma {c : Nat → Nat} {l : Nat} (hinj : ∀ i j, i < l → j < l → c i = c j → i = j) (Q : Nat) :
    ∀ ys : List (Nat × Nat), nodupKeys ys = true → (∀ p ∈ ys, Q ≤ p.2 ∨ ∃ i, i < l ∧ c i = p.1) →
    prodTo (fun i => ylook ys (c i) Q) l * Q ^ ys.length ≤ prodSnd ys * Q ^ l := by
  intro ys
  induction ys with
  | nil =>
    intro _ _
    simp only [ylook, prodTo_const, List.length_nil, Nat.pow_zero, Nat.mul_one, prodSnd, Nat.one_mul]
    exact Nat.le_refl _
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    intro hnd hcond
    simp only [nodupKeys, Bool.and_eq_true] at hnd
    have ih' := ih hnd.2 (fun p hp => hcond p (List.mem_cons_of_mem _ hp))
    have hfree : ylook t a Q = Q := ylook_free t a Q hnd.1
    simp only [prodSnd, List.length_cons, Nat.pow_succ]
    by_cases hon : ∃ i, i < l ∧ c i = a
    · obtain ⟨i0, hi0, hci0⟩ := hon
      have hch := prodTo_change (fun i => ylook ((a, b) :: t) (c i) Q) (fun i => ylook t (c i) Q) l i0 hi0
        (fun i hi hne => by
          simp only [ylook]
          rw [if_neg (fun e => hne (hinj i i0 hi hi0 (by rw [e, hci0])))])
      try dsimp only at hch
      have hg : ylook t (c i0) Q = Q := by rw [hci0, hfree]
      have hf : ylook ((a, b) :: t) (c i0) Q = b := by rw [hci0]; simp [ylook]
      rw [hg, hf] at hch
      -- hch : prodTo f l * Q = prodTo g l * b
      calc prodTo (fun i => ylook ((a, b) :: t) (c i) Q) l * (Q ^ t.length * Q)
          = (prodTo (fun i => ylook ((a, b) :: t) (c i) Q) l * Q) * Q ^ t.length := by grind
        _ = (prodTo (fun i => ylook t (c i) Q) l * Q ^ t.length) * b := by rw [hch]; grind
        _ ≤ (prodSnd t * Q ^ l) * b := Nat.mul_le_mul_right _ ih'
        _ = b * prodSnd t * Q ^ l := by grind
    · have hQb : Q ≤ b := by
        rcases hcond (a, b) (List.mem_cons_self ..) with h | h
        · exact h
        · exact absurd h hon
      have heq : prodTo (fun i => ylook ((a, b) :: t) (c i) Q) l = prodTo (fun i => ylook t (c i) Q) l :=
        prodTo_congr _ _ l (fun i hi => by
          simp only [ylook]
          rw [if_neg (fun e => hon ⟨i, hi, e⟩)])
      rw [heq]
      calc prodTo (fun i => ylook t (c i) Q) l * (Q ^ t.length * Q)
          = (prodTo (fun i => ylook t (c i) Q) l * Q ^ t.length) * Q := by grind
        _ ≤ (prodSnd t * Q ^ l) * b := Nat.mul_le_mul ih' hQb
        _ = b * prodSnd t * Q ^ l := by grind


/-! ## Certificates -/

/-- A multiplicative LP-duality certificate for the leaf `(IN, OUT)` of a branch tree on vertex membership.
Vertices above `M` share the weight `Pinf`; the multiplier of a vertex is `Y v / Q`; `mn / md` bounds the gain
per step; each cut `(S, k, ln, ld)` is a subtour inequality with multiplier `ln / ld`. -/
structure Cert where
  l : Nat
  a0 : Nat
  M : Nat
  mn : Nat
  md : Nat
  Q : Nat
  Pinf : Nat
  Pdef : Nat
  Pt : T
  ys : List (Nat × Nat)
  maxS : Nat
  cuts : List Cut
  IN : List Nat
  OUT : List Nat

def Cert.P (C : Cert) (v : Nat) : Nat := if v ≤ C.M then C.Pt.get v C.Pdef else C.Pinf
def Cert.Y (C : Cert) (v : Nat) : Nat := ylook C.ys v C.Q
def Cert.CL (C : Cert) (v w : Nat) : Nat := if v ≤ C.maxS then cutsL C.cuts v w else 1
def Cert.CR (C : Cert) (v w : Nat) : Nat := if v ≤ C.maxS then cutsR C.cuts v w else 1

def Cert.skip (C : Cert) (v w : Nat) : Bool :=
  (w == 1) || (v == 3 && w == 2) || (v == 5 && w == 3) || C.OUT.contains v || C.OUT.contains w

def Cert.edgeOK (C : Cert) (v w m : Nat) : Bool :=
  C.skip v w || decide (2 * C.md * C.Q * (w * C.P v) * C.CL v w ≤ C.mn * m * (v * C.P w) * (C.Y v * C.CR v w))

def Cert.checkV (C : Cert) (v : Nat) : Bool := C.edgeOK v (U v) 3 && C.edgeOK v (D v) 1

def Cert.cutOK (C : Cert) (ct : Cut) : Bool :=
  decide (ct.S.length < C.l) && ct.S.contains ct.k && decide (0 < ct.ld) && decide (ct.ld ≤ ct.ln) &&
  ct.S.all (fun x => decide (x ≤ C.maxS))

def Cert.yOK (C : Cert) (p : Nat × Nat) : Bool := decide (p.1 ≤ C.M) && (decide (C.Q ≤ p.2) || C.IN.contains p.1)

def Cert.globalOK (C : Cert) : Bool :=
  decide (3 ≤ C.l) && decide (2 ^ C.l < 3 ^ (C.a0 + 1)) && decide (1 ≤ C.M) &&
  decide (0 < C.md) && decide (C.md ≤ C.mn) && decide (C.md ≤ (C.M + 1) * (C.mn - C.md)) &&
  decide (0 < C.Q) && decide (0 < C.Pinf) && decide (0 < C.Pdef) && C.Pt.allPos &&
  nodupKeys C.ys && C.ys.all C.yOK && decide (C.maxS ≤ C.M) && C.cuts.all C.cutOK &&
  decide (3 ^ C.a0 * C.mn ^ C.l * prodSnd C.ys < 2 ^ C.l * C.md ^ C.l * C.Q ^ C.ys.length)

/-- the checked range of source vertices -/
def checkFrom (f : Nat → Bool) (v : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f v && checkFrom f (v + 1) n

theorem checkFrom_spec (f : Nat → Bool) : ∀ n v, checkFrom f v n = true → ∀ x, v ≤ x → x < v + n → f x = true := by
  intro n
  induction n with
  | zero => intro v _ x h1 h2; omega
  | succ n ih =>
    intro v h x h1 h2
    simp only [checkFrom, Bool.and_eq_true] at h
    by_cases e : x = v
    · subst e; exact h.1
    · exact ih (v + 1) h.2 x (by omega) (by omega)

theorem cutsL_one (cs : List Cut) (maxS v w : Nat) (hv : maxS < v)
    (h : ∀ ct ∈ cs, ct.S.contains ct.k = true ∧ ∀ x ∈ ct.S, x ≤ maxS) : cutsL cs v w = 1 ∧ cutsR cs v w = 1 := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons ct cs ih =>
    have h1 := h ct (List.mem_cons_self ..)
    have ih' := ih (fun ct' hct' => h ct' (List.mem_cons_of_mem _ hct'))
    have hp : plusB ct.S ct.k v w = false := by
      simp only [plusB]
      have : (v == ct.k) = false := by
        rw [beq_eq_false_iff_ne]; intro e; subst e
        have := h1.2 _ (List.contains_iff_mem.1 h1.1); omega
      rw [this]; rfl
    have hm : minusB ct.S ct.k v w = false := by
      simp only [minusB]
      have : ct.S.contains v = false := by
        rcases Bool.eq_false_or_eq_true (ct.S.contains v) with e | e
        · have := h1.2 _ (List.contains_iff_mem.1 e); omega
        · exact e
      rw [this]; rfl
    simp only [cutsL, cutsR, Cut.fL, Cut.fR, hp, hm, ih'.1, ih'.2]
    exact ⟨rfl, rfl⟩


/-! ## Soundness -/

theorem Cert.sound (C : Cert) (hg : C.globalOK = true)
    (he : ∀ v, 2 ≤ v → v ≤ 2 * C.M → C.checkV v = true)
    (c : Nat → Nat) (hc : IsCycle c C.l)
    (hin : ∀ b ∈ C.IN, ∃ i, c i = b) (hout : ∀ b ∈ C.OUT, ∀ i, c i ≠ b) : False := by
  simp only [Cert.globalOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl3, hla⟩, hM⟩, hmd⟩, hmdn⟩, hloop⟩, hQ⟩, hPinf⟩, hPdef⟩, hPt⟩, hnd⟩, hys⟩, hmaxS⟩,
    hcuts⟩, hfin⟩ := hg
  have hl : 0 < C.l := by omega
  have hPpos : ∀ v, 0 < C.P v := by
    intro v; unfold Cert.P; split
    · exact T.get_pos _ _ hPt hPdef v
    · exact hPinf
  have hcutinfo : ∀ ct ∈ C.cuts, ct.S.length < C.l ∧ ct.S.contains ct.k = true ∧ 0 < ct.ld ∧ ct.ld ≤ ct.ln ∧
      ∀ x ∈ ct.S, x ≤ C.maxS := by
    intro ct hct
    have := hcuts ct hct
    simp only [Cert.cutOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  have hyinfo : ∀ p ∈ C.ys, p.1 ≤ C.M ∧ (C.Q ≤ p.2 ∨ p.1 ∈ C.IN) := by
    intro p hp
    have := hys p hp
    simp only [Cert.yOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at this
    exact this
  have hCL : ∀ v w, C.CL v w = cutsL C.cuts v w ∧ C.CR v w = cutsR C.cuts v w := by
    intro v w
    unfold Cert.CL Cert.CR
    by_cases hv : v ≤ C.maxS
    · simp only [hv, ite_true, and_self]
    · simp only [hv, ite_false]
      have := cutsL_one C.cuts C.maxS v w (by omega)
        (fun ct hct => ⟨(hcutinfo ct hct).2.1, (hcutinfo ct hct).2.2.2.2⟩)
      exact ⟨this.1.symm, this.2.symm⟩
  -- the edge inequality along every step of the cycle
  have hE : ∀ i, 2 * C.md * C.Q * (c (i + 1) * C.P (c i)) * cutsL C.cuts (c i) (c (i + 1))
      ≤ C.mn * mult c i * (c i * C.P (c (i + 1))) * (C.Y (c i) * cutsR C.cuts (c i) (c (i + 1))) := by
    intro i
    have h2 := hc.two_le hl3 i
    by_cases hv : c i ≤ 2 * C.M
    · have hsk : C.skip (c i) (c (i + 1)) = false := by
        unfold Cert.skip
        have a1 : (c (i + 1) == 1) = false := beq_eq_false_iff_ne.2 (hc.ne_one hl3 (i + 1))
        have a2 : (c i == 3 && c (i + 1) == 2) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h : c i = 3
          · exact Or.inr (beq_eq_false_iff_ne.2 (fun e => hc.no32 hl3 i ⟨h, e⟩))
          · exact Or.inl (beq_eq_false_iff_ne.2 h)
        have a3 : (c i == 5 && c (i + 1) == 3) = false := by
          rw [Bool.and_eq_false_iff]
          by_cases h : c i = 5
          · exact Or.inr (beq_eq_false_iff_ne.2 (fun e => hc.no53 hl3 i ⟨h, e⟩))
          · exact Or.inl (beq_eq_false_iff_ne.2 h)
        have a4 : C.OUT.contains (c i) = false := by
          rcases Bool.eq_false_or_eq_true (C.OUT.contains (c i)) with e | e
          · exact absurd rfl (hout _ (List.contains_iff_mem.1 e) i)
          · exact e
        have a5 : C.OUT.contains (c (i + 1)) = false := by
          rcases Bool.eq_false_or_eq_true (C.OUT.contains (c (i + 1))) with e | e
          · exact absurd rfl (hout _ (List.contains_iff_mem.1 e) (i + 1))
          · exact e
        rw [a1, a2, a3, a4, a5]; rfl
      have hchk := he (c i) h2 hv
      simp only [Cert.checkV, Bool.and_eq_true] at hchk
      rw [← (hCL (c i) (c (i + 1))).1, ← (hCL (c i) (c (i + 1))).2]
      by_cases hu : c (i + 1) = U (c i)
      · have hm : mult c i = 3 := by simp [mult, hu]
        have h1 := hchk.1
        rw [← hu] at h1
        simp only [Cert.edgeOK, hsk, Bool.false_or, decide_eq_true_eq] at h1
        rw [hm]; exact h1
      · have hd : c (i + 1) = D (c i) := (hc.step i).resolve_left hu
        have hm : mult c i = 1 := by simp [mult, hu]
        have h1 := hchk.2
        rw [← hd] at h1
        simp only [Cert.edgeOK, hsk, Bool.false_or, decide_eq_true_eq] at h1
        rw [hm]; exact h1
    · -- both endpoints lie above M: the generic loop bound
      have hv' : C.M < c i := by omega
      have hw : C.M < c (i + 1) := by rcases hc.step i with h | h <;> rw [h] <;> simp only [U, D] <;> omega
      have hPv : C.P (c i) = C.Pinf := by simp only [Cert.P]; rw [if_neg (by omega)]
      have hPw : C.P (c (i + 1)) = C.Pinf := by simp only [Cert.P]; rw [if_neg (by omega)]
      have hY : C.Y (c i) = C.Q := ylook_big C.ys C.M (c i) C.Q (fun p hp => (hyinfo p hp).1) hv'
      have hcl := cutsL_one C.cuts C.maxS (c i) (c (i + 1)) (by omega)
        (fun ct hct => ⟨(hcutinfo ct hct).2.1, (hcutinfo ct hct).2.2.2.2⟩)
      rw [hPv, hPw, hY, hcl.1, hcl.2]
      have hmn : C.mn = C.md + (C.mn - C.md) := by omega
      have hMv : (C.M + 1) * (C.mn - C.md) ≤ c i * (C.mn - C.md) := Nat.mul_le_mul_right _ (by omega)
      have key : 2 * c (i + 1) * C.md ≤ mult c i * c i * C.mn := by
        by_cases hu : c (i + 1) = U (c i)
        · have hm : mult c i = 3 := by simp [mult, hu]
          have hw2 : 2 * c (i + 1) ≤ 3 * c i + 1 := by rw [hu]; unfold U; omega
          have s1 : 2 * c (i + 1) * C.md ≤ (3 * c i + 1) * C.md := Nat.mul_le_mul_right _ hw2
          have s2 : (3 * c i + 1) * C.md = 3 * (c i * C.md) + C.md := by grind
          have s3 : mult c i * c i * C.mn = 3 * (c i * C.md) + 3 * (c i * (C.mn - C.md)) := by
            rw [hm]; conv => lhs; rw [hmn]
            grind
          omega
        · have hd : c (i + 1) = D (c i) := (hc.step i).resolve_left hu
          have hm : mult c i = 1 := by simp [mult, hu]
          have hw2 : 2 * c (i + 1) ≤ c i + 1 := by rw [hd]; unfold D; omega
          have s1 : 2 * c (i + 1) * C.md ≤ (c i + 1) * C.md := Nat.mul_le_mul_right _ hw2
          have s2 : (c i + 1) * C.md = c i * C.md + C.md := by grind
          have s3 : mult c i * c i * C.mn = c i * C.md + c i * (C.mn - C.md) := by
            rw [hm]; conv => lhs; rw [hmn]
            grind
          omega
      calc 2 * C.md * C.Q * (c (i + 1) * C.Pinf) * 1 = (2 * c (i + 1) * C.md) * (C.Q * C.Pinf) := by grind
        _ ≤ (mult c i * c i * C.mn) * (C.Q * C.Pinf) := Nat.mul_le_mul_right _ key
        _ = C.mn * mult c i * (c i * C.Pinf) * (C.Q * 1) := by grind
  -- multiply around the cycle
  have hprod := prodTo_le _ _ C.l (fun i _ => hE i)
  have hc0 : c C.l = c 0 := by have := hc.per 0; rwa [Nat.zero_add] at this
  have hcpos : 0 < c 0 := by have := hc.two_le hl3 0; omega
  have shc : prodTo (fun i => c (i + 1)) C.l = prodTo c C.l := prodTo_shift c C.l hc0 hcpos
  have shP : prodTo (fun i => C.P (c (i + 1))) C.l = prodTo (fun i => C.P (c i)) C.l :=
    prodTo_shift (fun i => C.P (c i)) C.l (by simp only [hc0]) (hPpos _)
  have hmult : prodTo (fun i => mult c i) C.l = 3 ^ countTo (fun i => decide (c (i + 1) = U (c i))) C.l :=
    prodTo_iteP (fun i => c (i + 1) = U (c i)) 3 C.l
  have eL : prodTo (fun i => 2 * C.md * C.Q * (c (i + 1) * C.P (c i)) * cutsL C.cuts (c i) (c (i + 1))) C.l
      = (2 * C.md * C.Q) ^ C.l * (prodTo c C.l * prodTo (fun i => C.P (c i)) C.l)
        * prodTo (fun i => cutsL C.cuts (c i) (c (i + 1))) C.l := by
    rw [prodTo_mul (fun i => 2 * C.md * C.Q * (c (i + 1) * C.P (c i))) (fun i => cutsL C.cuts (c i) (c (i + 1))),
      prodTo_mul (fun _ => 2 * C.md * C.Q) (fun i => c (i + 1) * C.P (c i)), prodTo_const,
      prodTo_mul (fun i => c (i + 1)) (fun i => C.P (c i)), shc]
  have eR : prodTo (fun i => C.mn * mult c i * (c i * C.P (c (i + 1))) * (C.Y (c i) * cutsR C.cuts (c i) (c (i + 1)))) C.l
      = (C.mn ^ C.l * 3 ^ countTo (fun i => decide (c (i + 1) = U (c i))) C.l)
        * (prodTo c C.l * prodTo (fun i => C.P (c i)) C.l)
        * (prodTo (fun i => C.Y (c i)) C.l * prodTo (fun i => cutsR C.cuts (c i) (c (i + 1))) C.l) := by
    rw [prodTo_mul (fun i => C.mn * mult c i * (c i * C.P (c (i + 1))))
        (fun i => C.Y (c i) * cutsR C.cuts (c i) (c (i + 1))),
      prodTo_mul (fun i => C.mn * mult c i) (fun i => c i * C.P (c (i + 1))),
      prodTo_mul (fun _ => C.mn) (fun i => mult c i), prodTo_const, hmult,
      prodTo_mul (fun i => c i) (fun i => C.P (c (i + 1))), shP,
      prodTo_mul (fun i => C.Y (c i)) (fun i => cutsR C.cuts (c i) (c (i + 1)))]
  rw [eL, eR] at hprod
  -- cancel the cut factors and the vertex weights
  have hcutle := cuts_prod_le hc hl C.cuts (fun ct hct => ⟨(hcutinfo ct hct).1, (hcutinfo ct hct).2.2.2.1⟩)
  have hX : 0 < prodTo c C.l * prodTo (fun i => C.P (c i)) C.l :=
    Nat.mul_pos (prodTo_pos c C.l (fun i _ => by have := hc.two_le hl3 i; omega))
      (prodTo_pos _ C.l (fun i _ => hPpos _))
  have hCLp : 0 < prodTo (fun i => cutsL C.cuts (c i) (c (i + 1))) C.l :=
    prodTo_pos _ C.l (fun i _ => cutsL_pos C.cuts (fun ct hct => ⟨(hcutinfo ct hct).2.2.1,
      (hcutinfo ct hct).2.2.2.1⟩) _ _)
  generalize prodTo c C.l * prodTo (fun i => C.P (c i)) C.l = X at hprod hX
  generalize prodTo (fun i => cutsL C.cuts (c i) (c (i + 1))) C.l = CLp at hprod hcutle hCLp
  generalize prodTo (fun i => cutsR C.cuts (c i) (c (i + 1))) C.l = CRp at hprod hcutle
  generalize hA : countTo (fun i => decide (c (i + 1) = U (c i))) C.l = a at hprod
  have h1 : (2 * C.md * C.Q) ^ C.l * (X * CLp)
      ≤ (C.mn ^ C.l * 3 ^ a * prodTo (fun i => C.Y (c i)) C.l) * (X * CLp) := by
    calc (2 * C.md * C.Q) ^ C.l * (X * CLp) = (2 * C.md * C.Q) ^ C.l * X * CLp := by grind
      _ ≤ C.mn ^ C.l * 3 ^ a * X * (prodTo (fun i => C.Y (c i)) C.l * CRp) := hprod
      _ ≤ C.mn ^ C.l * 3 ^ a * X * (prodTo (fun i => C.Y (c i)) C.l * CLp) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcutle)
      _ = (C.mn ^ C.l * 3 ^ a * prodTo (fun i => C.Y (c i)) C.l) * (X * CLp) := by grind
  have h2 := Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos hX hCLp)
  -- the vertex multipliers
  have hyl := ylemma hc.inj C.Q C.ys hnd (fun p hp => by
    rcases (hyinfo p hp).2 with h | h
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := hin p.1 h
      exact Or.inr ⟨i % C.l, Nat.mod_lt _ hl, by rw [hc.mod]; exact hi⟩)
  have hQl : 0 < C.Q ^ C.l := Nat.pow_pos hQ
  have h3 : (2 ^ C.l * C.md ^ C.l * C.Q ^ C.ys.length) * C.Q ^ C.l
      ≤ (C.mn ^ C.l * 3 ^ a * prodSnd C.ys) * C.Q ^ C.l := by
    calc (2 ^ C.l * C.md ^ C.l * C.Q ^ C.ys.length) * C.Q ^ C.l
        = (2 * C.md * C.Q) ^ C.l * C.Q ^ C.ys.length := by rw [Nat.mul_pow, Nat.mul_pow]; grind
      _ ≤ (C.mn ^ C.l * 3 ^ a * prodTo (fun i => C.Y (c i)) C.l) * C.Q ^ C.ys.length :=
          Nat.mul_le_mul_right _ h2
      _ = (C.mn ^ C.l * 3 ^ a) * (prodTo (fun i => ylook C.ys (c i) C.Q) C.l * C.Q ^ C.ys.length) := by
          simp only [Cert.Y]; grind
      _ ≤ (C.mn ^ C.l * 3 ^ a) * (prodSnd C.ys * C.Q ^ C.l) := Nat.mul_le_mul_left _ hyl
      _ = (C.mn ^ C.l * 3 ^ a * prodSnd C.ys) * C.Q ^ C.l := by grind
  have h4 := Nat.le_of_mul_le_mul_right h3 hQl
  -- the number of up-steps
  have hstep := prodTo_le _ _ C.l (fun i _ => hc.step_le i)
  rw [prodTo_mul (fun i => mult c i) c, hmult, hA, prodTo_mul (fun _ => 2) (fun i => c (i + 1)), prodTo_const,
    shc] at hstep
  have h32 : 3 ^ a ≤ 2 ^ C.l :=
    Nat.le_of_mul_le_mul_right hstep (prodTo_pos c C.l (fun i _ => by have := hc.two_le hl3 i; omega))
  have ha : a ≤ C.a0 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).1 (Nat.lt_of_le_of_lt h32 hla)
    omega
  have h5 : 3 ^ a ≤ 3 ^ C.a0 := Nat.pow_le_pow_right (by decide) ha
  have h6 : C.mn ^ C.l * 3 ^ a * prodSnd C.ys ≤ 3 ^ C.a0 * C.mn ^ C.l * prodSnd C.ys := by
    calc C.mn ^ C.l * 3 ^ a * prodSnd C.ys = 3 ^ a * (C.mn ^ C.l * prodSnd C.ys) := by grind
      _ ≤ 3 ^ C.a0 * (C.mn ^ C.l * prodSnd C.ys) := Nat.mul_le_mul_right _ h5
      _ = 3 ^ C.a0 * C.mn ^ C.l * prodSnd C.ys := by grind
  omega


/-! ## Branch trees on vertex membership -/

inductive BT where
  | leaf : Cert → BT
  | br : Nat → BT → BT → BT

/-- every leaf certificate passes its checks and carries the sets `IN`, `OUT` of its position in the tree -/
def BT.ok (l : Nat) : BT → List Nat → List Nat → Prop
  | .leaf C, IN, OUT => C.IN = IN ∧ C.OUT = OUT ∧ C.l = l ∧ C.globalOK = true ∧
      (∀ v, 2 ≤ v → v ≤ 2 * C.M → C.checkV v = true)
  | .br b t1 t2, IN, OUT => BT.ok l t1 (b :: IN) OUT ∧ BT.ok l t2 IN (b :: OUT)

theorem ok_leaf {l : Nat} {IN OUT : List Nat} (C : Cert) (h1 : C.IN = IN) (h2 : C.OUT = OUT) (h3 : C.l = l)
    (hg : C.globalOK = true) (he : ∀ v, 2 ≤ v → v ≤ 2 * C.M → C.checkV v = true) :
    BT.ok l (.leaf C) IN OUT := ⟨h1, h2, h3, hg, he⟩

theorem ok_br {l : Nat} {IN OUT : List Nat} (b : Nat) {t1 t2 : BT} (h1 : BT.ok l t1 (b :: IN) OUT)
    (h2 : BT.ok l t2 IN (b :: OUT)) : BT.ok l (.br b t1 t2) IN OUT := ⟨h1, h2⟩

theorem BT.sound (t : BT) (l : Nat) : ∀ IN OUT, BT.ok l t IN OUT → ∀ c, IsCycle c l →
    (∀ b ∈ IN, ∃ i, c i = b) → (∀ b ∈ OUT, ∀ i, c i ≠ b) → False := by
  induction t with
  | leaf C =>
    intro IN OUT h c hc hin hout
    obtain ⟨h1, h2, h3, hg, he⟩ := h
    subst h1 h2 h3
    exact Cert.sound C hg he c hc hin hout
  | br b t1 t2 ih1 ih2 =>
    intro IN OUT h c hc hin hout
    by_cases hb : ∃ i, c i = b
    · apply ih1 (b :: IN) OUT h.1 c hc _ hout
      intro x hx
      rcases List.mem_cons.1 hx with e | e
      · rw [e]; exact hb
      · exact hin x e
    · apply ih2 IN (b :: OUT) h.2 c hc hin
      intro x hx i
      rcases List.mem_cons.1 hx with e | e
      · rw [e]; exact fun e' => hb ⟨i, e'⟩
      · exact hout x e i

end Q281Gaps
