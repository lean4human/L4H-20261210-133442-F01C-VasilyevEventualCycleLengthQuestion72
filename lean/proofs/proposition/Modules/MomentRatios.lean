import Mathlib
import CoarseCore

/-! Integral positivity, log-convexity and exact seeds are explicit hypotheses.
NOTE.md supplies their PAPER integral proof. This file proves the all-index
algebraic propagation and normalized constants without new axioms. -/
namespace MomentRatios

theorem successive_ratio_mono (m : ℕ → ℝ)
    (hp : ∀ k, 0 < m k) (hc : ∀ k, m (k+1)^2 ≤ m k*m (k+2)) :
    Monotone (fun k => m (k+1)/m k) := by
  apply monotone_nat_of_le_succ
  intro k
  apply (div_le_div_iff₀ (hp k) (hp (k+1))).2
  nlinarith [hc k]

theorem two_step_factor (m : ℕ → ℝ) (hp : ∀ k, 0 < m k) (k : ℕ) :
    (m (k+1)/m k)*(m (k+2)/m (k+1))=m (k+2)/m k := by
  field_simp [ne_of_gt (hp k),ne_of_gt (hp (k+1))]

theorem two_step_ratio_mono (m : ℕ → ℝ)
    (hp : ∀ k, 0 < m k) (hc : ∀ k, m (k+1)^2 ≤ m k*m (k+2)) :
    Monotone (fun k => m (k+2)/m k) := by
  have hs := successive_ratio_mono m hp hc
  intro a b hab
  change m (a+2)/m a ≤ m (b+2)/m b
  rw [←two_step_factor m hp a,←two_step_factor m hp b]
  exact mul_le_mul (hs hab) (hs (Nat.add_le_add_right hab 1))
    (le_of_lt (div_pos (hp (a+2)) (hp (a+1))))
    (le_of_lt (div_pos (hp (b+1)) (hp b)))

theorem uniform_two_step_lower (m : ℕ → ℝ)
    (hp : ∀ k, 0 < m k) (hc : ∀ k, m (k+1)^2 ≤ m k*m (k+2))
    (c : ℝ) (hseed : c*m 0 < m 2) (k : ℕ) : c*m k < m (k+2) := by
  have hs := two_step_ratio_mono m hp hc (Nat.zero_le k)
  have h0 : c < m 2/m 0 := (lt_div_iff₀ (hp 0)).2 hseed
  exact (lt_div_iff₀ (hp k)).1 (lt_of_lt_of_le h0 hs)

theorem scaled_step_lower (x xp C Cp c : ℝ)
    (hC : 0 < C) (hCp : 512*C ≤ Cp)
    (hx : 0 < x) (hc : 0 ≤ c) (hs : c*x < xp) :
    512*c*(C*x) < Cp*xp := by
  have hpositive : 0 < Cp := by linarith
  calc
    512*c*(C*x)=(512*C)*(c*x) := by ring
    _ ≤ Cp*(c*x) := mul_le_mul_of_nonneg_right hCp (mul_nonneg hc (le_of_lt hx))
    _ < Cp*xp := mul_lt_mul_of_pos_left hs hpositive

theorem normalized_step_300 (x xp C Cp : ℝ)
    (hC : 0 < C) (hCp : 512*C ≤ Cp) (hx : 0 < x)
    (hs : (1/153000 : ℝ)*x < xp) :
    (1/300 : ℝ)*(C*x) < Cp*xp := by
  have hp : 0 < C*x := mul_pos hC hx
  have h := scaled_step_lower x xp C Cp (1/153000) hC hCp hx (by norm_num) hs
  have hnum : (1/300 : ℝ) < 512*(1/153000) := by norm_num
  exact lt_trans (mul_lt_mul_of_pos_right hnum hp) h

theorem normalized_step_298 (x xp C Cp : ℝ)
    (hC : 0 < C) (hCp : 512*C ≤ Cp) (hx : 0 < x)
    (hs : (65705/10^10 : ℝ)*x < xp) :
    (1/298 : ℝ)*(C*x) < Cp*xp := by
  have hp : 0 < C*x := mul_pos hC hx
  have h := scaled_step_lower x xp C Cp (65705/10^10) hC hCp hx (by norm_num) hs
  have hnum : (1/298 : ℝ) < 512*(65705/10^10) := by norm_num
  exact lt_trans (mul_lt_mul_of_pos_right hnum hp) h

theorem two_step_upper (m : ℕ → ℝ) (u : ℝ) (hu : 0 ≤ u)
    (hs : ∀ k, m (k+1) ≤ u*m k) (k : ℕ) :
    m (k+2) ≤ u^2*m k := by
  have h1 := hs k
  have h2 := hs (k+1)
  have h3 := mul_le_mul_of_nonneg_left h1 hu
  nlinarith

theorem normalized_step_upper_30 (x xp C Cp : ℝ)
    (hC : 0 < C) (hx : 0 < x) (hxp : 0 ≤ xp)
    (hs : xp ≤ (1/250 : ℝ)^2*x) (hc : Cp ≤ 2048*C) :
    Cp*xp < (1/30 : ℝ)*(C*x) := by
  have hp : 0 < C*x := mul_pos hC hx
  calc
    Cp*xp ≤ (2048*C)*xp := mul_le_mul_of_nonneg_right hc hxp
    _ ≤ (2048*C)*((1/250 : ℝ)^2*x) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _=(2048*(1/250 : ℝ)^2)*(C*x) := by ring
    _ < (1/30 : ℝ)*(C*x) := mul_lt_mul_of_pos_right (by norm_num) hp

end MomentRatios
