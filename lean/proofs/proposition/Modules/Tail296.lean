import Mathlib
import Core296Errors

noncomputable section

namespace ExplicitTail296

/-- First-crossing arithmetic; all analytic inputs remain explicit. -/
theorem first_crossing (S : ℕ → ℝ) (N : ℕ)
    (hstart : (1:ℝ)/2 < S 0)
    (hend : S N ≤ (1:ℝ)/2)
    (hstep : ∀ j : ℕ, S j / 2000 < S (j+1)) :
    ∃ j : ℕ, j ≤ N ∧ (1:ℝ)/4000 < S j ∧ S j ≤ (1:ℝ)/2 := by
  let hex : ∃ j : ℕ, S j ≤ (1:ℝ)/2 := ⟨N,hend⟩
  let j := Nat.find hex
  have hj : S j ≤ (1:ℝ)/2 := Nat.find_spec hex
  have hjN : j ≤ N := Nat.find_min' hex hend
  have hjpos : 0 < j := by
    by_contra hh
    have hjzero : j=0 := by omega
    rw [hjzero] at hj
    linarith
  have hprev : ¬ S (j-1) ≤ (1:ℝ)/2 := Nat.find_min hex (by omega)
  have hprevgt : (1:ℝ)/2 < S (j-1) := lt_of_not_ge hprev
  have hs := hstep (j-1)
  have hindex : j-1+1=j := by omega
  rw [hindex] at hs
  refine ⟨j,hjN,?_,hj⟩
  linarith

/-- Integer distance supplies the margin for either zero or nonzero M. -/
theorem integer_margin (M : ℤ) (z e : ℝ)
    (he : (1:ℝ)/4000 < |e|) (heupper : |e| ≤ (1:ℝ)/2)
    (hid : (M:ℝ)=z-e) : (1:ℝ)/4000 < |z| := by
  by_cases hM : M=0
  · have hze : z=e := by
      have hz : z-e=0 := by simpa [hM] using hid.symm
      exact sub_eq_zero.mp hz
    simpa [hze] using he
  · have hMabs : (1:ℝ) ≤ |(M:ℝ)| := by
      have hp : (0:ℤ) < |M| := abs_pos.mpr hM
      have ho : (1:ℤ) ≤ |M| := by omega
      exact_mod_cast ho
    have htriangle : |(M:ℝ)| ≤ |z|+|e| := by
      rw [hid]
      exact abs_sub z e
    linarith

theorem integer_linear_form_margin (M r : ℤ) (L e : ℝ)
    (he : (1:ℝ)/4000 < |e|) (heupper : |e| ≤ (1:ℝ)/2)
    (hid : (M:ℝ)=(r:ℝ)*L-e) :
    (1:ℝ)/4000 < |(r:ℝ)| * |L| := by
  simpa [abs_mul] using integer_margin M ((r:ℝ)*L) e he heupper hid


def rho : ℝ := 2643/10000
def kappa : ℝ := 223/50
def alpha : ℝ := 9/2
def delta : ℝ := 1/25
def D : ℝ := 56000*377^4/9

theorem step_integer_certificate : (153000:ℕ)*25^4 < 74^4*2000 := by decide +kernel

theorem normalized_step_comparison :
    (1:ℝ)/2000 < ((74:ℝ)/25)^4/153000 := by norm_num

theorem growth_integer_certificate :
    (377:ℕ)^50*2643^223 < 10000^223 := by decide +kernel

theorem onset_integer_certificate :
    ((56000:ℕ)*377^4)^50*20^223 < 9^50*10^(2*500) := by decide +kernel

theorem kappa_pos : 0<kappa := by norm_num [kappa]
theorem rho_pos : 0<rho := by norm_num [rho]
theorem rho_lt_one : rho<1 := by norm_num [rho]

theorem rpow_kappa_50 (x : ℝ) (hx : 0≤x) :
    (x^kappa)^50=x^223 := by
  rw [←Real.rpow_natCast (x^kappa) 50,←Real.rpow_mul hx]
  norm_num [kappa,Real.rpow_natCast]

theorem rpow_delta_50 (x : ℝ) (hx : 0≤x) :
    (x^delta)^50=x^2 := by
  rw [←Real.rpow_natCast (x^delta) 50,←Real.rpow_mul hx]
  norm_num [delta,Real.rpow_natCast]

theorem delta_add_kappa : delta+kappa=alpha := by norm_num [delta,kappa,alpha]

theorem growth_base : (377:ℝ)<rho^(-kappa) := by
  have hp : (377:ℝ)^50*rho^223<1 := by
    have hc : (377:ℝ)^50*2643^223<10000^223 := by
      exact_mod_cast growth_integer_certificate
    rw [rho,div_pow,←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<10000^223)).2
    simpa [div_mul_eq_mul_div] using hc
  have hpow : (377:ℝ)^50 < (rho^(-kappa))^50 := by
    have hr : (rho^(-kappa))^50=(rho^223)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt rho_pos),inv_pow,rpow_kappa_50 rho (le_of_lt rho_pos)]
    rw [hr]
    have hh : (377:ℝ)^50 < 1/(rho^223) :=
      (lt_div_iff₀ (pow_pos rho_pos 223)).2 (by simpa using hp)
    simpa [one_div] using hh
  by_contra hh
  have hge : rho^(-kappa)≤(377:ℝ) := le_of_not_gt hh
  have hrnonneg : 0≤rho^(-kappa) := Real.rpow_nonneg (le_of_lt rho_pos) _
  have hhpow : (rho^(-kappa))^50≤(377:ℝ)^50 := by gcongr
  exact (not_lt_of_ge hhpow) hpow

/-- The previous failed crossing turns the growth certificate into an
explicit coefficient budget. No logarithm estimate is assumed. -/
theorem index_budget (H : ℝ) (hH : 0<H) (n : ℕ) (hn : 4≤n)
    (hprev : 1/(20*H)<rho^(n-4)) :
    (377:ℝ)^n < 377^4*(20*H)^kappa := by
  have hnonneg : 0≤rho := le_of_lt rho_pos
  have hA : (377:ℝ)^(n-4)≤(rho^(-kappa))^(n-4) := by
    gcongr
    exact le_of_lt growth_base
  have hexchange : (rho^(-kappa))^(n-4)=(rho^(n-4))^(-kappa) := by
    rw [←Real.rpow_natCast (rho^(-kappa)) (n-4),←Real.rpow_mul hnonneg]
    rw [←Real.rpow_natCast rho (n-4),←Real.rpow_mul hnonneg]
    congr 1
    ring
  have hdecrease : (rho^(n-4))^(-kappa)<(1/(20*H))^(-kappa) := by
    exact Real.rpow_lt_rpow_of_neg (by positivity) hprev (by linarith [kappa_pos])
  have hinv : (1/(20*H))^(-kappa)=(20*H)^kappa := by
    rw [one_div,Real.inv_rpow (by positivity : (0:ℝ)≤20*H)]
    rw [Real.rpow_neg (by positivity : (0:ℝ)≤20*H),inv_inv]
  have hsmall : (377:ℝ)^(n-4)<(20*H)^kappa := by
    calc
      (377:ℝ)^(n-4) ≤ (rho^(-kappa))^(n-4) := hA
      _ = (rho^(n-4))^(-kappa) := hexchange
      _ < (1/(20*H))^(-kappa) := hdecrease
      _ = (20*H)^kappa := hinv
  have hsplit : n=4+(n-4) := by omega
  rw [hsplit,pow_add]
  exact mul_lt_mul_of_pos_left hsmall (by positivity)

theorem onset_power_bound (H : ℝ) (hH : (10:ℝ)^500≤H) :
    D*(20:ℝ)^kappa < H^delta := by
  have hHpos : 0<H := lt_of_lt_of_le (by positivity) hH
  have hc : ((56000:ℝ)*377^4)^50*20^223 <
      9^50*(10:ℝ)^(2*500) := by exact_mod_cast onset_integer_certificate
  have h10 : ((10:ℝ)^500)^2=(10:ℝ)^(2*500) := by
    rw [←pow_mul]
  have hX : (D*(20:ℝ)^kappa)^50 < ((10:ℝ)^500)^2 := by
    rw [mul_pow,rpow_kappa_50 20 (by positivity),D,div_pow]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<9^50)).2
    simpa [h10,mul_comm] using hc
  have hH2 : ((10:ℝ)^500)^2≤H^2 := by gcongr
  have hstrict : (D*(20:ℝ)^kappa)^50 < H^2 := lt_of_lt_of_le hX hH2
  by_contra hh
  have hge : H^delta≤D*(20:ℝ)^kappa := le_of_not_gt hh
  have hpow : (H^delta)^50≤(D*(20:ℝ)^kappa)^50 := by gcongr
  rw [rpow_delta_50 H (le_of_lt hHpos)] at hpow
  linarith

/-- Pure scalar onset conversion. Its input is the explicit quantitative
selector output, not the analytic construction or a hidden source theorem. -/
theorem onset_comparison (H : ℝ) (hH : (10:ℝ)^500≤H) :
    H^(-alpha) < (9/(56000*377^4))*(20*H)^(-kappa) := by
  have hHpos : 0<H := lt_of_lt_of_le (by positivity) hH
  have hX := onset_power_bound H hH
  have hDpos : 0<D := by norm_num [D]
  have hproduct : (D*(20:ℝ)^kappa)*H^kappa < H^alpha := by
    calc
      (D*(20:ℝ)^kappa)*H^kappa < H^delta*H^kappa :=
        mul_lt_mul_of_pos_right hX (Real.rpow_pos_of_pos hHpos kappa)
      _ = H^alpha := by rw [←Real.rpow_add hHpos,delta_add_kappa]
  have hi : 1/(H^alpha) < 1/((D*(20:ℝ)^kappa)*H^kappa) := by
    apply one_div_lt_one_div_of_lt
    · positivity
    · exact hproduct
  have hconst : (9:ℝ)/(56000*377^4)=D⁻¹ := by norm_num [D]
  rw [Real.rpow_neg (le_of_lt hHpos)]
  rw [hconst,Real.rpow_neg (by positivity : (0:ℝ)≤20*H)]
  rw [Real.mul_rpow (by positivity : (0:ℝ)≤20) (le_of_lt hHpos)]
  simpa [one_div,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using hi

theorem tail45_of_quantitative_bound (H L : ℝ) (hH : (10:ℝ)^500≤H)
    (hbound : (9/(56000*377^4))*(20*H)^(-kappa)< |L|) :
    H^(-alpha)< |L| := lt_trans (onset_comparison H hH) hbound

theorem quantitative_bound_of_selected (H L e : ℝ) (r M : ℤ) (n : ℕ)
    (hH : 0<H)
    (he : (1:ℝ)/4000< |e|) (heupper : |e| ≤(1:ℝ)/2)
    (hid : (M:ℝ)=(r:ℝ)*L-e)
    (hgrowth : |(r:ℝ)| ≤((14:ℝ)/9)*377^n)
    (hindex : (377:ℝ)^n≤377^4*(20*H)^kappa) :
    (9/(56000*377^4))*(20*H)^(-kappa)< |L| := by
  have hm := integer_linear_form_margin M r L e he heupper hid
  have hcoef : |(r:ℝ)| ≤((14:ℝ)/9)*377^4*(20*H)^kappa := by
    calc
      |(r:ℝ)| ≤((14:ℝ)/9)*377^n := hgrowth
      _ ≤ ((14:ℝ)/9)*(377^4*(20*H)^kappa) := by gcongr
      _ = ((14:ℝ)/9)*377^4*(20*H)^kappa := by ring
  have hm' : (1:ℝ)/4000<(((14:ℝ)/9)*377^4*(20*H)^kappa)* |L| :=
    lt_of_lt_of_le hm (mul_le_mul_of_nonneg_right hcoef (abs_nonneg L))
  have hbase : (0:ℝ)<((14:ℝ)/9)*377^4*(20*H)^kappa := by positivity
  have hdiv : (1:ℝ)/4000 / (((14:ℝ)/9)*377^4*(20*H)^kappa)< |L| := by
    apply (div_lt_iff₀ hbase).2
    simpa [mul_comm] using hm'
  have hrewrite : (1:ℝ)/4000 / (((14:ℝ)/9)*377^4*(20*H)^kappa) =
      (9/(56000*377^4))*(20*H)^(-kappa) := by
    rw [Real.rpow_neg (by positivity : (0:ℝ)≤20*H)]
    field_simp
    ring
  rw [hrewrite] at hdiv
  exact hdiv

/-- Complete finite-envelope consumer. The actual integral family,
phase binding, growth and index budget are all explicit hypotheses. -/
theorem tail45_of_envelopes (H L : ℝ) (N base : ℕ)
    (S e : ℕ → ℝ) (r M : ℕ → ℤ)
    (hH : (10:ℝ)^500≤H)
    (hstart : (1:ℝ)/2<S 0) (hend : S N≤(1:ℝ)/2)
    (hstep : ∀ j, S j/2000<S (j+1))
    (hphase : ∀ j, |e j| =S j)
    (hidentity : ∀ j, (M j:ℝ)=(r j:ℝ)*L-e j)
    (hgrowth : ∀ j, |(r j:ℝ)| ≤((14:ℝ)/9)*377^(base+4*j))
    (hindex : (377:ℝ)^(base+4*N)≤377^4*(20*H)^kappa) :
    H^(-alpha)< |L| := by
  obtain ⟨j,hj,hm,hu⟩ := first_crossing S N hstart hend hstep
  apply tail45_of_quantitative_bound H L hH
  apply quantitative_bound_of_selected H L (e j) (r j) (M j) (base+4*j)
    (lt_of_lt_of_le (by positivity) hH)
  · simpa [hphase j] using hm
  · simpa [hphase j] using hu
  · exact hidentity j
  · exact hgrowth j
  · calc
      (377:ℝ)^(base+4*j) ≤ (377:ℝ)^(base+4*N) := by gcongr; norm_num
      _ ≤ 377^4*(20*H)^kappa := hindex

theorem envelope_eventually_crosses (Q : ℝ) (hQ : 0<Q) (base : ℕ) :
    ∃ N : ℕ, 2*Q*rho^(base+4*N)≤(1:ℝ)/2 := by
  have hbase : 0<2*Q*rho^base := by exact mul_pos (by positivity) (pow_pos rho_pos base)
  have hfour : rho^4<1 := by norm_num [rho]
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (by norm_num : (0:ℝ)<1/2) hbase) hfour
  refine ⟨N,le_of_lt ?_⟩
  have hmul := (lt_div_iff₀ hbase).1 hN
  rw [pow_add,pow_mul]
  simpa [mul_assoc,mul_comm,mul_left_comm] using hmul

/-- A uniform source-family consumer. It derives the crossing index from
the stated error bound rather than assuming an index cutoff. The source
integrals, integer clearing and parity binding remain explicit inputs. -/
theorem quantitative_bound_of_families (H Q L : ℝ) (base : ℕ)
    (S e : ℕ → ℝ) (r M : ℕ → ℤ)
    (hH : 0<H) (hQ : 0<Q) (hcomp : Q≤5*H)
    (hstart : (1:ℝ)/2<S 0)
    (hstep : ∀ j, S j/2000<S (j+1))
    (hupper : ∀ j, S j≤2*Q*rho^(base+4*j))
    (hphase : ∀ j, |e j| =S j)
    (hidentity : ∀ j, (M j:ℝ)=(r j:ℝ)*L-e j)
    (hgrowth : ∀ j, |(r j:ℝ)| ≤((14:ℝ)/9)*377^(base+4*j)) :
    (9/(56000*377^4))*(20*H)^(-kappa)< |L| := by
  obtain ⟨N,hN⟩ := envelope_eventually_crosses Q hQ base
  let hex : ∃ j : ℕ, S j≤(1:ℝ)/2 := ⟨N,le_trans (hupper N) hN⟩
  let j := Nat.find hex
  have hj : S j≤(1:ℝ)/2 := Nat.find_spec hex
  have hjpos : 0<j := by
    by_contra hh
    have hjzero : j=0 := by omega
    rw [hjzero] at hj
    linarith
  have hprevgt : (1:ℝ)/2<S (j-1) :=
    lt_of_not_ge (Nat.find_min hex (by omega))
  have hnext := hstep (j-1)
  have hjsucc : j-1+1=j := by omega
  rw [hjsucc] at hnext
  have hmargin : (1:ℝ)/4000<S j := by linarith
  let n := base+4*j
  have hn : 4≤n := by dsimp [n]; omega
  have hpredindex : base+4*(j-1)=n-4 := by dsimp [n]; omega
  have hu := hupper (j-1)
  rw [hpredindex] at hu
  have hbefore : (1:ℝ)/2<2*Q*rho^(n-4) := lt_of_lt_of_le hprevgt hu
  have hpnonneg : 0≤rho^(n-4) := pow_nonneg (le_of_lt rho_pos) _
  have hcompare : 2*Q*rho^(n-4)≤10*H*rho^(n-4) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcomp) hpnonneg]
  have hprev : 1/(20*H)<rho^(n-4) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<20*H)).2
    nlinarith
  apply quantitative_bound_of_selected H L (e j) (r j) (M j) n hH
  · simpa [hphase j] using hmargin
  · simpa [hphase j] using hj
  · exact hidentity j
  · exact hgrowth j
  · exact le_of_lt (index_budget H hH n hn hprev)

theorem tail45_of_families (H Q L : ℝ) (base : ℕ)
    (S e : ℕ → ℝ) (r M : ℕ → ℤ)
    (hH : (10:ℝ)^500≤H) (hQ : 0<Q) (hcomp : Q≤5*H)
    (hstart : (1:ℝ)/2<S 0)
    (hstep : ∀ j, S j/2000<S (j+1))
    (hupper : ∀ j, S j≤2*Q*rho^(base+4*j))
    (hphase : ∀ j, |e j| =S j)
    (hidentity : ∀ j, (M j:ℝ)=(r j:ℝ)*L-e j)
    (hgrowth : ∀ j, |(r j:ℝ)| ≤((14:ℝ)/9)*377^(base+4*j)) :
    H^(-alpha)< |L| := by
  apply tail45_of_quantitative_bound H L hH
  exact quantitative_bound_of_families H Q L base S e r M
    (lt_of_lt_of_le (by positivity) hH) hQ hcomp hstart hstep hupper hphase hidentity hgrowth

/-- Coverage consumer only: the actual finite and integral-family source
statements remain hypotheses. Their ranges meet at the stated cutoff. -/
theorem global45_of_finite_and_tail (H L : ℝ) (hH : 4≤H)
    (hfinite : H≤(10:ℝ)^500 → H^(-(4:ℝ))≤|L|)
    (htail : (10:ℝ)^500≤H → H^(-alpha)≤|L|) :
    H^(-alpha)≤|L| := by
  by_cases hsmall : H≤(10:ℝ)^500
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by norm_num [alpha] : -alpha≤-(4:ℝ))) (hfinite hsmall)
  · apply htail
    have hcut : (10:ℝ)^500≤(10:ℝ)^500 := by norm_num
    exact le_trans hcut (le_of_not_ge hsmall)

theorem negative_half_power_comparison (x b : ℝ) (hx : 0<x) (hb : 0<b)
    (hcert : b^2≤x^9) : x^(-alpha)≤1/b := by
  have hpow : (x^alpha)^2=x^9 := by
    rw [←Real.rpow_natCast (x^alpha) 2,←Real.rpow_mul (le_of_lt hx)]
    norm_num [alpha,Real.rpow_natCast]
  have hrnonneg : 0≤x^alpha := Real.rpow_nonneg (le_of_lt hx) _
  have hbase : b≤x^alpha := by
    by_contra hh
    have hlt : x^alpha<b := lt_of_not_ge hh
    have hltpow : (x^alpha)^2<b^2 := by gcongr
    rw [hpow] at hltpow
    exact (not_lt_of_ge hcert) hltpow
  rw [Real.rpow_neg (le_of_lt hx)]
  simpa [one_div] using one_div_le_one_div_of_le hb hbase

theorem small_height_two : (2:ℝ)^(-alpha)≤(1:ℝ)/16 :=
  negative_half_power_comparison 2 16 (by norm_num) (by norm_num) (by norm_num)

theorem small_height_three : (3:ℝ)^(-alpha)≤(1:ℝ)/110 :=
  negative_half_power_comparison 3 110 (by norm_num) (by norm_num) (by norm_num)

/-- Literal natural-height coverage including the exceptional height3.
The finite estimates and the actual tail producer are explicit inputs. -/
theorem global45_nat_height (H : ℕ) (L : ℝ) (hH : 2≤H)
    (hsmall2 : H=2 → (1:ℝ)/16≤|L|)
    (hsmall3 : H=3 → (1:ℝ)/110≤|L|)
    (hfinite : 4≤H → H≤10^500 → (H:ℝ)^(-(4:ℝ))≤|L|)
    (htail : 10^500≤H → (H:ℝ)^(-alpha)≤|L|) :
    (H:ℝ)^(-alpha)≤|L| := by
  by_cases htwo : H=2
  · subst H
    exact le_trans small_height_two (hsmall2 rfl)
  by_cases hthree : H=3
  · subst H
    exact le_trans small_height_three (hsmall3 rfl)
  have hfour : 4≤H := by omega
  apply global45_of_finite_and_tail (H:ℝ) L (by exact_mod_cast hfour)
  · intro hh
    exact hfinite hfour (by exact_mod_cast hh)
  · intro hh
    exact htail (by exact_mod_cast hh)


end ExplicitTail296
