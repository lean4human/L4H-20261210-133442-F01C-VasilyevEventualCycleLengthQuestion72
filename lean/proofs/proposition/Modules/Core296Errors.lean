import Seed296
import Norm1258

/-! Actual integral-defined errors under the 74/25 regularized clearing.
No integer partial-fraction identity or linear-form conclusion is assumed here. -/
namespace ActualCore296

open MeasureTheory Set ActualCoreMoments ActualCoreSeeds
open EffectiveLCM.Rational296

noncomputable def clearing (k : ℕ) : ℝ :=
  70 * (regularizedDenominator (2*k) : ℝ) * 2^k

noncomputable def innerError (k : ℕ) : ℝ := clearing k * innerMoment k
noncomputable def outerError (k : ℕ) : ℝ := (-1 : ℝ)^k * (clearing k * outerMoment k)

theorem clearing_eq_seed (k : ℕ) : clearing k = ActualSeed296.clearing k := rfl

theorem clearing_positive (k : ℕ) : 0 < clearing k := by
  have h : (0 : ℝ) < (regularizedDenominator (2*k) : ℝ) := by
    exact_mod_cast regularized_pos (2*k)
  unfold clearing
  positivity

theorem clearing_upper (k : ℕ) : clearing k ≤ 70*(2*(74/25 : ℝ)^2)^k := by
  have h := (regularized_real_bounds (2*k)).1
  calc
    clearing k ≤ 70*((74/25 : ℝ)^(2*k))*2^k := by
      unfold clearing
      gcongr
    _ = 70*(2*(74/25 : ℝ)^2)^k := by rw [pow_mul, mul_pow]; ring

theorem clearing_two_step (k : ℕ) :
    (74/25 : ℝ)^4 * clearing k < clearing (k+2) := by
  have hu := (regularized_real_bounds (2*k)).1
  have hl := (regularized_real_bounds (2*(k+2))).2
  have hexp : 2*(k+2)=2*k+4 := by omega
  rw [hexp, pow_add] at hl
  have hgap : (74/25 : ℝ)^4 * (regularizedDenominator (2*k) : ℝ) <
      4*(regularizedDenominator (2*(k+2)) : ℝ) := by
    rw [hexp]
    calc
      _ ≤ (74/25 : ℝ)^4 * (74/25 : ℝ)^(2*k) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ < _ := by simpa only [mul_comm] using hl
  have h := mul_lt_mul_of_pos_right hgap (by positivity : (0:ℝ)<70*2^k)
  unfold clearing
  rw [pow_add]
  convert h using 1 <;> ring

theorem inner_sharp_bound (z : ℝ) (hz : z ∈ Icc (0:ℝ) 5) : innerBase z ≤ 5/1258 := by
  have hs : 0 ≤ z^2 ∧ z^2 ≤ 25 := ⟨sq_nonneg z, by nlinarith [hz.1,hz.2]⟩
  exact EntrantEnhancement.Norm1258.g_upper (z^2) hs.1 hs.2

theorem outer_sharp_bound (z : ℝ) (hz : z ∈ Icc (5:ℝ) 7) : outerBase z ≤ 5/1258 := by
  have h := outer_bound z hz
  linarith

theorem inner_sharp_step_upper (k : ℕ) :
    innerMoment (k+1) ≤ (5/1258 : ℝ)*innerMoment k := by
  apply integral_moment_step_upper innerBase weight (5/1258) k
  · exact ae_restrict_of_forall_mem measurableSet_Icc inner_nonnegative
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro z hz
    exact le_of_lt (weight_positive z ⟨hz.1,by linarith [hz.2]⟩)
  · exact ae_restrict_of_forall_mem measurableSet_Icc inner_sharp_bound
  · exact inner_integrable k
  · exact inner_integrable (k+1)

theorem outer_sharp_step_upper (k : ℕ) :
    outerMoment (k+1) ≤ (5/1258 : ℝ)*outerMoment k := by
  apply integral_moment_step_upper outerBase weight (5/1258) k
  · exact ae_restrict_of_forall_mem measurableSet_Icc outer_nonnegative
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro z hz
    exact le_of_lt (weight_positive z ⟨by linarith [hz.1],hz.2⟩)
  · exact ae_restrict_of_forall_mem measurableSet_Icc outer_sharp_bound
  · exact outer_integrable k
  · exact outer_integrable (k+1)

theorem inner_sharp_uniform_upper (k : ℕ) :
    innerMoment k ≤ (5/1176 : ℝ)*(5/1258)^k := by
  induction k with
  | zero => simpa using inner_zero_upper
  | succ k ih =>
    calc
      innerMoment (k+1) ≤ (5/1258 : ℝ)*innerMoment k := inner_sharp_step_upper k
      _ ≤ (5/1258 : ℝ)*((5/1176)*(5/1258)^k) := by gcongr
      _ = (5/1176 : ℝ)*(5/1258)^(k+1) := by ring

theorem outer_sharp_uniform_upper (k : ℕ) :
    outerMoment k ≤ (2/1176 : ℝ)*(5/1258)^k := by
  induction k with
  | zero => simpa using outer_zero_upper
  | succ k ih =>
    calc
      outerMoment (k+1) ≤ (5/1258 : ℝ)*outerMoment k := outer_sharp_step_upper k
      _ ≤ (5/1258 : ℝ)*((2/1176)*(5/1258)^k) := by gcongr
      _ = (2/1176 : ℝ)*(5/1258)^(k+1) := by ring

theorem inner_positive (k : ℕ) : 0 < innerError k :=
  mul_pos (clearing_positive k) (ActualCoreMoments.inner_positive k)

theorem outer_magnitude (k : ℕ) : |outerError k| = clearing k*outerMoment k := by
  simp [outerError, abs_mul, abs_pow, abs_of_pos (clearing_positive k),
    abs_of_pos (ActualCoreMoments.outer_positive k)]

theorem inner_magnitude (k : ℕ) : |innerError k| = innerError k := abs_of_pos (inner_positive k)

theorem inner_nonzero (k : ℕ) : innerError k ≠ 0 := ne_of_gt (inner_positive k)

theorem outer_nonzero (k : ℕ) : outerError k ≠ 0 := by
  have h : 0 < |outerError k| := by
    rw [outer_magnitude]
    exact mul_pos (clearing_positive k) (ActualCoreMoments.outer_positive k)
  exact abs_pos.mp h

theorem outer_sign (k : ℕ) : (-1 : ℝ)^k * outerError k > 0 := by
  have hpow : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
    rw [← mul_pow]
    norm_num
  unfold outerError
  rw [← mul_assoc, hpow, one_mul]
  exact mul_pos (clearing_positive k) (ActualCoreMoments.outer_positive k)

theorem inner_upper (k : ℕ) : |innerError k| < (33/125 : ℝ)^(2*k) := by
  have hbase : 2*(74/25 : ℝ)^2*(5/1258) ≤ (33/125 : ℝ)^2 := by norm_num
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2*(74/25 : ℝ)^2*(5/1258)) hbase k
  have hrho : (0:ℝ) < ((33/125 : ℝ)^2)^k := by positivity
  rw [inner_magnitude]
  calc
    innerError k ≤ (70*(2*(74/25 : ℝ)^2)^k)*((5/1176)*(5/1258)^k) := by
      exact mul_le_mul (clearing_upper k) (inner_sharp_uniform_upper k)
        (le_of_lt (ActualCoreMoments.inner_positive k)) (by positivity)
    _ = (25/84 : ℝ)*(2*(74/25 : ℝ)^2*(5/1258))^k := by simp only [mul_pow]; ring
    _ ≤ (25/84 : ℝ)*((33/125 : ℝ)^2)^k := by gcongr
    _ < ((33/125 : ℝ)^2)^k := by nlinarith
    _ = (33/125 : ℝ)^(2*k) := by rw [pow_mul]

theorem outer_upper (k : ℕ) : |outerError k| < (33/125 : ℝ)^(2*k) := by
  have hbase : 2*(74/25 : ℝ)^2*(5/1258) ≤ (33/125 : ℝ)^2 := by norm_num
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2*(74/25 : ℝ)^2*(5/1258)) hbase k
  have hrho : (0:ℝ) < ((33/125 : ℝ)^2)^k := by positivity
  rw [outer_magnitude]
  calc
    clearing k*outerMoment k ≤ (70*(2*(74/25 : ℝ)^2)^k)*((2/1176)*(5/1258)^k) := by
      exact mul_le_mul (clearing_upper k) (outer_sharp_uniform_upper k)
        (le_of_lt (ActualCoreMoments.outer_positive k)) (by positivity)
    _ = (5/42 : ℝ)*(2*(74/25 : ℝ)^2*(5/1258))^k := by simp only [mul_pow]; ring
    _ ≤ (5/42 : ℝ)*((33/125 : ℝ)^2)^k := by gcongr
    _ < ((33/125 : ℝ)^2)^k := by nlinarith
    _ = (33/125 : ℝ)^(2*k) := by rw [pow_mul]

theorem normalized_strong_step (x xp C Cp : ℝ) (hC : 0<C) (hx : 0<x)
    (hscale : (74/25 : ℝ)^4*C < Cp) (hraw : (1/153000 : ℝ)*x < xp) :
    (1/2000 : ℝ)*(C*x) < Cp*xp := by
  have hCp : 0<Cp := lt_trans (by positivity) hscale
  have hmargin : (1/2000 : ℝ) < (74/25 : ℝ)^4*(1/153000) := by norm_num
  calc
    (1/2000 : ℝ)*(C*x) < ((74/25 : ℝ)^4*(1/153000))*(C*x) :=
      mul_lt_mul_of_pos_right hmargin (mul_pos hC hx)
    _ = ((74/25 : ℝ)^4*C)*((1/153000)*x) := by ring
    _ < Cp*((1/153000)*x) :=
      mul_lt_mul_of_pos_right hscale (by positivity)
    _ < Cp*xp := mul_lt_mul_of_pos_left hraw hCp

theorem inner_step_lower (k : ℕ) :
    (1/2000 : ℝ)*|innerError k| < |innerError (k+2)| := by
  rw [inner_magnitude, inner_magnitude]
  exact normalized_strong_step _ _ _ _ (clearing_positive k)
    (ActualCoreMoments.inner_positive k) (clearing_two_step k) (inner_strong_two_step k)

theorem outer_step_lower (k : ℕ) :
    (1/2000 : ℝ)*|outerError k| < |outerError (k+2)| := by
  rw [outer_magnitude, outer_magnitude]
  exact normalized_strong_step _ _ _ _ (clearing_positive k)
    (ActualCoreMoments.outer_positive k) (clearing_two_step k) (outer_strong_two_step k)

theorem inner_parity_seed (k : ℕ) (hk : k=1 ∨ k=2) : (1/4000 : ℝ) < |innerError k| := by
  rw [inner_magnitude]
  exact ActualSeed296.actual_inner_parity_seeds k hk

theorem outer_parity_seed (k : ℕ) (hk : k=1 ∨ k=2) : (1/4000 : ℝ) < |outerError k| := by
  rw [outer_magnitude]
  exact ActualSeed296.actual_outer_parity_seeds k hk

end ActualCore296
