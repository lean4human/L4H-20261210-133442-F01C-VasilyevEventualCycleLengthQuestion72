import Mathlib
import ActualPartialFractions

/-! Uniform coarse bounds for the three-factor Salikhov core.
Only real polynomial/rational inequalities and numerical base comparisons are
proved. No integral estimate, arithmetic denominator or Hata theorem is proved
by this module. -/
namespace CollatzCoarseCore

def N (y : ℝ) : ℝ := y*(y-25)*(y-49)
def D (y : ℝ) : ℝ := (1225-y)^2
noncomputable def g (y : ℝ) : ℝ := N y / D y

def S1 (y : ℝ) : ℝ := 1500625-308700*y+18501*y^2-250*y^3
def S2 (y : ℝ) : ℝ := 1500625+311150*y-18943*y^2+256*y^3

def bernstein3 (b0 b1 b2 b3 t : ℝ) : ℝ :=
    b0*(1-t)^3 + 3*b1*t*(1-t)^2 + 3*b2*t^2*(1-t) + b3*t^3

theorem bernstein3_nonneg (b0 b1 b2 b3 t : ℝ)
    (h0 : 0≤b0) (h1 : 0≤b1) (h2 : 0≤b2) (h3 : 0≤b3)
    (ht0 : 0≤t) (ht1 : t≤1) : 0≤bernstein3 b0 b1 b2 b3 t := by
  have ht : 0≤1-t := by linarith
  unfold bernstein3
  positivity

theorem S1_piece0 (y : ℝ) (hlo : 0≤y) (hhi : y≤(25/4:ℝ)) :
    0≤S1 y := by
  let t : ℝ := (y-0)/((25/4:ℝ)-0)
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<(25/4:ℝ)-0)]
    linarith
  have hb := bernstein3_nonneg 1500625 857500 (7284375/16:ℝ) (7453125/32:ℝ) t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S1 y = bernstein3 1500625 857500 (7284375/16:ℝ) (7453125/32:ℝ) t := by
    dsimp [S1,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S1_piece1 (y : ℝ) (hlo : (25/4:ℝ)≤y) (hhi : y≤(75/8:ℝ)) :
    0≤S1 y := by
  let t : ℝ := (y-(25/4:ℝ))/((75/8:ℝ)-(25/4:ℝ))
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<(75/8:ℝ)-(25/4:ℝ))]
    linarith
  have hb := bernstein3_nonneg (7453125/32:ℝ) (7790625/64:ℝ) (7105625/128:ℝ) (6818125/256:ℝ) t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S1 y = bernstein3 (7453125/32:ℝ) (7790625/64:ℝ) (7105625/128:ℝ) (6818125/256:ℝ) t := by
    dsimp [S1,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S1_piece2 (y : ℝ) (hlo : (75/8:ℝ)≤y) (hhi : y≤(175/16:ℝ)) :
    0≤S1 y := by
  let t : ℝ := (y-(75/8:ℝ))/((175/16:ℝ)-(75/8:ℝ))
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<(175/16:ℝ)-(75/8:ℝ))]
    linarith
  have hb := bernstein3_nonneg (6818125/256:ℝ) (6243125/512:ℝ) (7258125/1024:ℝ) (21223125/2048:ℝ) t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S1 y = bernstein3 (6818125/256:ℝ) (6243125/512:ℝ) (7258125/1024:ℝ) (21223125/2048:ℝ) t := by
    dsimp [S1,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S1_piece3 (y : ℝ) (hlo : (175/16:ℝ)≤y) (hhi : y≤(25/2:ℝ)) :
    0≤S1 y := by
  let t : ℝ := (y-(175/16:ℝ))/((25/2:ℝ)-(175/16:ℝ))
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<(25/2:ℝ)-(175/16:ℝ))]
    linarith
  have hb := bernstein3_nonneg (21223125/2048:ℝ) (1745625/128:ℝ) (809375/32:ℝ) 44375 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S1 y = bernstein3 (21223125/2048:ℝ) (1745625/128:ℝ) (809375/32:ℝ) 44375 t := by
    dsimp [S1,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S1_piece4 (y : ℝ) (hlo : (25/2:ℝ)≤y) (hhi : y≤25) :
    0≤S1 y := by
  let t : ℝ := (y-(25/2:ℝ))/(25-(25/2:ℝ))
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<25-(25/2:ℝ))]
    linarith
  have hb := bernstein3_nonneg 44375 (788125/4:ℝ) 825000 1440000 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S1 y = bernstein3 44375 (788125/4:ℝ) 825000 1440000 t := by
    dsimp [S1,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S1_nonneg (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : 0≤S1 y := by
  by_cases h0 : y≤(25/4:ℝ)
  · exact S1_piece0 y (by linarith) h0
  by_cases h1 : y≤(75/8:ℝ)
  · exact S1_piece1 y (by linarith) h1
  by_cases h2 : y≤(175/16:ℝ)
  · exact S1_piece2 y (by linarith) h2
  by_cases h3 : y≤(25/2:ℝ)
  · exact S1_piece3 y (by linarith) h3
  exact S1_piece4 y (by linarith) hhi

theorem S2_piece0 (y : ℝ) (hlo : 25≤y) (hhi : y≤37) :
    0≤S2 y := by
  let t : ℝ := (y-25)/(37-25)
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<37-25)]
    linarith
  have hb := bernstein3_nonneg 1440000 816000 204336 47376 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S2 y = bernstein3 1440000 816000 204336 47376 t := by
    dsimp [S2,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S2_piece1 (y : ℝ) (hlo : 37≤y) (hhi : y≤(77/2:ℝ)) :
    0≤S2 y := by
  let t : ℝ := (y-37)/((77/2:ℝ)-37)
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<(77/2:ℝ)-37)]
    linarith
  have hb := bernstein3_nonneg 47376 27756 (60963/4:ℝ) (42777/4:ℝ) t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S2 y = bernstein3 47376 27756 (60963/4:ℝ) (42777/4:ℝ) t := by
    dsimp [S2,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S2_piece2 (y : ℝ) (hlo : (77/2:ℝ)≤y) (hhi : y≤40) :
    0≤S2 y := by
  let t : ℝ := (y-(77/2:ℝ))/(40-(77/2:ℝ))
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<40-(77/2:ℝ))]
    linarith
  have hb := bernstein3_nonneg (42777/4:ℝ) (24591/4:ℝ) 9570 21825 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S2 y = bernstein3 (42777/4:ℝ) (24591/4:ℝ) 9570 21825 t := by
    dsimp [S2,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S2_piece3 (y : ℝ) (hlo : 40≤y) (hhi : y≤43) :
    0≤S2 y := by
  let t : ℝ := (y-40)/(43-40)
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<43-40)]
    linarith
  have hb := bernstein3_nonneg 21825 46335 106176 208260 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S2 y = bernstein3 21825 46335 106176 208260 t := by
    dsimp [S2,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S2_piece4 (y : ℝ) (hlo : 43≤y) (hhi : y≤49) :
    0≤S2 y := by
  let t : ℝ := (y-43)/(49-43)
  have ht0 : 0≤t := by
    dsimp [t]
    exact div_nonneg (by linarith) (by norm_num)
  have ht1 : t≤1 := by
    dsimp [t]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<49-43)]
    linarith
  have hb := bernstein3_nonneg 208260 412428 785568 1382976 t
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : S2 y = bernstein3 208260 412428 785568 1382976 t := by
    dsimp [S2,bernstein3,t]
    ring
  rw [heq]
  exact hb

theorem S2_nonneg (y : ℝ) (hlo : 25≤y) (hhi : y≤49) : 0≤S2 y := by
  by_cases h0 : y≤37
  · exact S2_piece0 y (by linarith) h0
  by_cases h1 : y≤(77/2:ℝ)
  · exact S2_piece1 y (by linarith) h1
  by_cases h2 : y≤40
  · exact S2_piece2 y (by linarith) h2
  by_cases h3 : y≤43
  · exact S2_piece3 y (by linarith) h3
  exact S2_piece4 y (by linarith) hhi

theorem g_inner_nonneg (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : 0≤g y := by
  unfold g N D
  apply div_nonneg
  · have hp := mul_nonneg hlo
      (mul_nonneg_of_nonpos_of_nonpos (by linarith : y-25≤0) (by linarith : y-49≤0))
    simpa [mul_assoc] using hp
  · positivity

theorem g_inner_upper (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : g y≤1/250 := by
  have hD : 0<D y := by unfold D; apply sq_pos_of_pos; linarith
  have hs := S1_nonneg y hlo hhi
  have hid : S1 y = D y - 250*N y := by unfold S1 D N; ring
  rw [hid] at hs
  unfold g
  apply (div_le_iff₀ hD).mpr
  nlinarith

theorem g_inner_abs (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : |g y|≤1/250 := by
  rw [abs_of_nonneg (g_inner_nonneg y hlo hhi)]
  exact g_inner_upper y hlo hhi

theorem g_outer_nonpos (y : ℝ) (hlo : 25≤y) (hhi : y≤49) : g y≤0 := by
  unfold g N D
  apply div_nonpos_of_nonpos_of_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · positivity

theorem g_outer_lower (y : ℝ) (hlo : 25≤y) (hhi : y≤49) : -(1/256)≤g y := by
  have hD : 0<D y := by unfold D; apply sq_pos_of_pos; linarith
  have hs := S2_nonneg y hlo hhi
  have hid : S2 y = D y + 256*N y := by unfold S2 D N; ring
  rw [hid] at hs
  unfold g
  apply (le_div_iff₀ hD).mpr
  nlinarith

theorem g_outer_abs (y : ℝ) (hlo : 25≤y) (hhi : y≤49) : |g y|≤1/256 := by
  rw [abs_of_nonpos (g_outer_nonpos y hlo hhi)]
  have h := g_outer_lower y hlo hhi
  linarith

theorem inner_witness : (1:ℝ)/252 < g (53/5) := by norm_num [g,N,D]

theorem witness_in_inner : (0:ℝ)≤53/5 ∧ (53/5:ℝ)≤25 := by norm_num

theorem distinct_peak_gap : (1:ℝ)/256 < g (53/5) := by
  have h := inner_witness
  norm_num at *
  linarith

theorem denominator_uniform (y : ℝ) (_hlo : 0≤y) (hhi : y≤49) :
    (1176:ℝ)≤1225-y := by linarith

theorem clearing_prefactor_lt_one : (70:ℝ)*5/1176<1 := by norm_num

theorem cauchy_base_lt :
    4*Real.sqrt (2*(3551*3575*3600:ℝ))/1125<1100 := by
  have hu : Real.sqrt (2*(3551*3575*3600:ℝ)) < 309375 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<309375)).mpr
    norm_num
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<1125)]
  linarith

theorem error_base_lt : 4*Real.sqrt ((1:ℝ)/125)<9/25 := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤(1:ℝ)/125)
  have hnonneg := Real.sqrt_nonneg ((1:ℝ)/125)
  nlinarith

theorem exponent_seven_margin : (1100:ℝ)*((9:ℝ)/25)^7<1 := by norm_num

/-- Replaces a bounded positive denominator by a divisible multiplier in
(M/2,M], allowing an elementary, deterministic exponential growth rate. -/
theorem regularized_multiple (D M : ℕ) (hD : 0<D) (hDM : D≤M) :
    D*(M/D)≤M ∧ M<2*(D*(M/D)) ∧ D∣D*(M/D) := by
  have hquot := Nat.div_pos hDM hD
  have hDle : D≤D*(M/D) := by
    calc
      D = D*1 := by omega
      _ ≤ D*(M/D) := Nat.mul_le_mul_left D (by omega)
  have hmod := Nat.mod_lt M hD
  have heq := Nat.mod_add_div M D
  exact ⟨Nat.mul_div_le M D,by omega,⟨M/D,rfl⟩⟩

/-- A positive cleared error smaller than one forces its common logarithmic
coefficient to be nonzero, provided the rational part is an integer. -/
theorem cleared_coefficient_ne_zero (r p : ℤ) (θ ε : ℝ)
    (hform : ε=(r:ℝ)*θ-(p:ℝ)) (hpos : 0<ε) (hlt : ε<1) : r≠0 := by
  intro hr
  subst r
  norm_num at hform
  have hp0 : (p:ℝ)<0 := by nlinarith
  have hp1 : (-1:ℝ)<(p:ℝ) := by nlinarith
  have hi0 : p<0 := by exact_mod_cast hp0
  have hi1 : (-1:ℤ)<p := by exact_mod_cast hp1
  omega

/-- A fixed nontrivial window gives an explicit lower bound on the first
integral; this is stronger than merely locating a point above the outer peak. -/
theorem inner_lower_window_polynomial (y : ℝ)
    (hlo : (21:ℝ)/2≤y) (hhi : y≤11) :
    0≤252*N y-D y := by
  have ht0 : 0≤2*y-21 := by linarith
  have ht1 : 2*y-21≤1 := by linarith
  have hb := bernstein3_nonneg (8477/4) (31171/12) (6550/3) 908 (2*y-21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have heq : 252*N y-D y =
      bernstein3 (8477/4) (31171/12) (6550/3) 908 (2*y-21) := by
    dsimp [N,D,bernstein3]
    ring
  rw [heq]
  exact hb

theorem inner_lower_window (y : ℝ) (hlo : (21:ℝ)/2≤y) (hhi : y≤11) :
    (1:ℝ)/252≤g y := by
  have hD : 0<D y := by unfold D; apply sq_pos_of_pos; linarith
  have hs := inner_lower_window_polynomial y hlo hhi
  unfold g
  apply (le_div_iff₀ hD).mpr
  nlinarith

theorem lower_window_in_x (z : ℝ) (hlo : (13:ℝ)/4≤z) (hhi : z≤33/10) :
    (1:ℝ)/252≤g (z^2) := by
  apply inner_lower_window
  · have hp := mul_nonneg (by linarith : 0≤z-13/4) (by linarith : 0≤z+13/4)
    nlinarith
  · have hp := mul_nonneg (by linarith : 0≤33/10-z) (by linarith : 0≤33/10+z)
    nlinarith

theorem lower_window_width : (33:ℝ)/10-13/4=1/20 := by norm_num

theorem lower_integral_constant : (1:ℝ)/20/1225=1/24500 := by norm_num

theorem lower_cleared_constant : (70:ℝ)/24500/2=1/700 := by norm_num

theorem relative_error_constant : (5:ℝ)/42*700=250/3 := by norm_num

end CollatzCoarseCore
