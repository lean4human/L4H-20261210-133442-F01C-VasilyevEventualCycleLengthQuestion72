import Mathlib
import CoarseCore
import IntegralLogConvex

open MeasureTheory Set

namespace ActualCoreMoments

noncomputable def weight (z : ℝ) : ℝ := 1/(1225-z^2)
noncomputable def innerBase (z : ℝ) : ℝ := CollatzCoarseCore.g (z^2)
noncomputable def outerBase (z : ℝ) : ℝ := -innerBase z
noncomputable def innerMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 5)
noncomputable def outerMeasure : Measure ℝ := volume.restrict (Icc (5:ℝ) 7)
noncomputable def innerMoment (k : ℕ) : ℝ := ∫ z, innerBase z^k*weight z ∂innerMeasure
noncomputable def outerMoment (k : ℕ) : ℝ := ∫ z, outerBase z^k*weight z ∂outerMeasure

theorem square_bounds_07 (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) :
    0 ≤ z^2 ∧ z^2 ≤ 49 := by
  constructor
  · positivity
  · have h := mul_nonneg (by linarith [hz.2] : 0 ≤ 7-z)
        (by linarith [hz.1] : 0 ≤ 7+z)
    nlinarith

theorem pole_separation (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) :
    0 < 1225-z^2 := by
  have h := square_bounds_07 z hz
  linarith

theorem weight_positive (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) :
    0 < weight z := by
  exact div_pos (by norm_num) (pole_separation z hz)

theorem weight_continuous : ContinuousOn weight (Icc (0:ℝ) 7) := by
  have hd : Continuous (fun z : ℝ => 1225-z^2) := by fun_prop
  exact continuousOn_const.div hd.continuousOn
    (fun z hz => ne_of_gt (pole_separation z hz))

theorem inner_continuous : ContinuousOn innerBase (Icc (0:ℝ) 7) := by
  have hn : Continuous (fun z : ℝ => z^2*(z^2-25)*(z^2-49)) := by fun_prop
  have hd : Continuous (fun z : ℝ => (1225-z^2)^2) := by fun_prop
  exact hn.continuousOn.div hd.continuousOn
    (fun z hz => pow_ne_zero 2 (ne_of_gt (pole_separation z hz)))

theorem outer_continuous : ContinuousOn outerBase (Icc (0:ℝ) 7) :=
  inner_continuous.neg

theorem inner_nonnegative (z : ℝ) (hz : z ∈ Icc (0:ℝ) 5) :
    0 ≤ innerBase z := by
  apply CollatzCoarseCore.g_inner_nonneg
  · positivity
  · have h := mul_nonneg (by linarith [hz.2] : 0 ≤ 5-z)
        (by linarith [hz.1] : 0 ≤ 5+z)
    nlinarith

theorem outer_nonnegative (z : ℝ) (hz : z ∈ Icc (5:ℝ) 7) :
    0 ≤ outerBase z := by
  have hl := mul_nonneg (by linarith [hz.1] : 0 ≤ z-5)
    (by linarith [hz.1] : 0 ≤ z+5)
  have hu := mul_nonneg (by linarith [hz.2] : 0 ≤ 7-z)
    (by linarith [hz.1] : 0 ≤ 7+z)
  have h := CollatzCoarseCore.g_outer_nonpos (z^2) (by nlinarith) (by nlinarith)
  exact neg_nonneg.mpr h

theorem inner_window_positive (z : ℝ) (hz : z ∈ Icc (3:ℝ) 4) :
    0 < innerBase z := by
  have hl := mul_nonneg (by linarith [hz.1] : 0 ≤ z-3)
    (by linarith [hz.1] : 0 ≤ z+3)
  have hu := mul_nonneg (by linarith [hz.2] : 0 ≤ 4-z)
    (by linarith [hz.1] : 0 ≤ 4+z)
  have hy : 0 < z^2 := by nlinarith
  have h25 : z^2-25 < 0 := by nlinarith
  have h49 : z^2-49 < 0 := by nlinarith
  change 0 < (z^2*(z^2-25)*(z^2-49))/(1225-z^2)^2
  apply div_pos
  · have h := mul_pos_of_neg_of_neg h25 h49
    simpa only [mul_assoc] using mul_pos hy h
  · exact sq_pos_of_pos (by nlinarith)

theorem outer_window_positive (z : ℝ) (hz : z ∈ Icc (6:ℝ) (13/2)) :
    0 < outerBase z := by
  have hl := mul_nonneg (by linarith [hz.1] : 0 ≤ z-6)
    (by linarith [hz.1] : 0 ≤ z+6)
  have hu := mul_nonneg (by linarith [hz.2] : 0 ≤ 13/2-z)
    (by linarith [hz.1] : 0 ≤ 13/2+z)
  have hy : 0 < z^2 := by nlinarith
  have h25 : 0 < z^2-25 := by nlinarith
  have h49 : z^2-49 < 0 := by nlinarith
  have hg : innerBase z < 0 := by
    change (z^2*(z^2-25)*(z^2-49))/(1225-z^2)^2 < 0
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hy h25) h49)
      (sq_pos_of_pos (by nlinarith))
  exact neg_pos.mpr hg

theorem inner_integrable (k : ℕ) :
    Integrable (fun z => innerBase z^k*weight z) innerMeasure := by
  have hs : Icc (0:ℝ) 5 ⊆ Icc (0:ℝ) 7 := by intro z hz; constructor <;> linarith [hz.1,hz.2]
  exact (((inner_continuous.mono hs).pow k).mul (weight_continuous.mono hs)).integrableOn_Icc

theorem outer_integrable (k : ℕ) :
    Integrable (fun z => outerBase z^k*weight z) outerMeasure := by
  have hs : Icc (5:ℝ) 7 ⊆ Icc (0:ℝ) 7 := by intro z hz; constructor <;> linarith [hz.1,hz.2]
  exact (((outer_continuous.mono hs).pow k).mul (weight_continuous.mono hs)).integrableOn_Icc

theorem integral_positive_of_window (F : ℝ → ℝ) (a b l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ b) (hlu : l < u)
    (hF : Integrable F (volume.restrict (Icc a b)))
    (hnonneg : ∀ z ∈ Icc a b, 0 ≤ F z)
    (hpos : ∀ z ∈ Icc l u, 0 < F z) :
    0 < ∫ z, F z ∂volume.restrict (Icc a b) := by
  apply (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc hnonneg) hF).2
  have hs : Icc l u ⊆ Icc a b := by
    intro z hz; constructor <;> linarith [hz.1,hz.2]
  have hv : 0 < (volume.restrict (Icc a b)) (Icc l u) := by
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hs,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu)
  have hsupport : Icc l u ⊆ Function.support F := by
    intro z hz
    exact ne_of_gt (hpos z hz)
  exact lt_of_lt_of_le hv (measure_mono hsupport)

theorem inner_positive (k : ℕ) : 0 < innerMoment k := by
  apply integral_positive_of_window (fun z => innerBase z^k*weight z) 0 5 3 4
    (by norm_num) (by norm_num) (by norm_num) (inner_integrable k)
  · intro z hz
    have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
    exact mul_nonneg (pow_nonneg (inner_nonnegative z hz) k) (le_of_lt (weight_positive z h7))
  · intro z hz
    have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
    exact mul_pos (pow_pos (inner_window_positive z hz) k) (weight_positive z h7)

theorem outer_positive (k : ℕ) : 0 < outerMoment k := by
  apply integral_positive_of_window (fun z => outerBase z^k*weight z) 5 7 6 (13/2)
    (by norm_num) (by norm_num) (by norm_num) (outer_integrable k)
  · intro z hz
    have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
    exact mul_nonneg (pow_nonneg (outer_nonnegative z hz) k) (le_of_lt (weight_positive z h7))
  · intro z hz
    have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
    exact mul_pos (pow_pos (outer_window_positive z hz) k) (weight_positive z h7)

theorem inner_logconvex : ∀ k, innerMoment (k+1)^2 ≤ innerMoment k*innerMoment (k+2) := by
  apply IntegralMoments.all_weighted_moments_logconvex innerBase weight
  · exact ae_restrict_of_forall_mem measurableSet_Icc inner_nonnegative
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro z hz
    apply le_of_lt (weight_positive z ?_)
    constructor <;> linarith [hz.1,hz.2]
  · exact inner_integrable
  · exact inner_positive

theorem outer_logconvex : ∀ k, outerMoment (k+1)^2 ≤ outerMoment k*outerMoment (k+2) := by
  apply IntegralMoments.all_weighted_moments_logconvex outerBase weight
  · exact ae_restrict_of_forall_mem measurableSet_Icc outer_nonnegative
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro z hz
    apply le_of_lt (weight_positive z ?_)
    constructor <;> linarith [hz.1,hz.2]
  · exact outer_integrable
  · exact outer_positive

theorem inner_two_step_lower (c : ℝ) (hseed : c*innerMoment 0 < innerMoment 2) (k : ℕ) :
    c*innerMoment k < innerMoment (k+2) :=
  MomentRatios.uniform_two_step_lower innerMoment inner_positive inner_logconvex c hseed k

theorem outer_two_step_lower (c : ℝ) (hseed : c*outerMoment 0 < outerMoment 2) (k : ℕ) :
    c*outerMoment k < outerMoment (k+2) :=
  MomentRatios.uniform_two_step_lower outerMoment outer_positive outer_logconvex c hseed k


theorem weight_upper (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) : weight z ≤ 1/1176 := by
  unfold weight
  apply (div_le_iff₀ (pole_separation z hz)).2
  have h := square_bounds_07 z hz
  nlinarith

theorem weight_lower (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) : (1/1225 : ℝ) ≤ weight z := by
  unfold weight
  apply (le_div_iff₀ (pole_separation z hz)).2
  nlinarith [sq_nonneg z]

theorem integral_constant_Icc (a b c : ℝ) (hab : a ≤ b) :
    (∫ _z in Icc a b, c)=(b-a)*c := by
  rw [MeasureTheory.setIntegral_const]
  change (volume (Icc a b)).toReal*c=(b-a)*c
  rw [Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem integral_upper_constant (F : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hF : Integrable F (volume.restrict (Icc a b)))
    (hbound : ∀ z ∈ Icc a b, F z ≤ c) :
    (∫ z in Icc a b, F z) ≤ (b-a)*c := by
  have hconst : Integrable (fun _ : ℝ => c) (volume.restrict (Icc a b)) :=
    continuousOn_const.integrableOn_Icc
  have h := MeasureTheory.integral_mono_ae hF hconst
    (ae_restrict_of_forall_mem measurableSet_Icc hbound)
  simpa only [integral_constant_Icc a b c hab] using h

theorem integral_lower_window (F : ℝ → ℝ) (a b l u c : ℝ)
    (hl : a ≤ l) (hu : u ≤ b) (hlu : l ≤ u)
    (hF : Integrable F (volume.restrict (Icc a b)))
    (hnonneg : ∀ z ∈ Icc a b, 0 ≤ F z)
    (hwindow : ∀ z ∈ Icc l u, c ≤ F z) :
    (u-l)*c ≤ ∫ z in Icc a b, F z := by
  have hs : Icc l u ⊆ Icc a b := by
    intro z hz; constructor <;> linarith [hz.1,hz.2]
  have hsmall : Integrable F (volume.restrict (Icc l u)) :=
    (show IntegrableOn F (Icc a b) volume from hF).mono_set hs
  have hconst : Integrable (fun _ : ℝ => c) (volume.restrict (Icc l u)) :=
    continuousOn_const.integrableOn_Icc
  have hfirst := MeasureTheory.integral_mono_ae hconst hsmall
    (ae_restrict_of_forall_mem measurableSet_Icc hwindow)
  rw [integral_constant_Icc l u c hlu] at hfirst
  have hsecond := MeasureTheory.setIntegral_mono_set
    (show IntegrableOn F (Icc a b) volume from hF)
    (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)
    (Filter.Eventually.of_forall (fun z hz => hs hz))
  exact le_trans hfirst hsecond

theorem inner_zero_upper : innerMoment 0 ≤ 5/1176 := by
  have h := integral_upper_constant (fun z => innerBase z^0*weight z) 0 5 (1/1176)
    (by norm_num) (inner_integrable 0) (by
      intro z hz
      simp only [pow_zero,one_mul]
      apply weight_upper z
      constructor <;> linarith [hz.1,hz.2])
  norm_num [innerMoment,innerMeasure] at h ⊢
  exact h

theorem outer_zero_upper : outerMoment 0 ≤ 2/1176 := by
  have h := integral_upper_constant (fun z => outerBase z^0*weight z) 5 7 (1/1176)
    (by norm_num) (outer_integrable 0) (by
      intro z hz
      simp only [pow_zero,one_mul]
      apply weight_upper z
      constructor <;> linarith [hz.1,hz.2])
  norm_num [outerMoment,outerMeasure] at h ⊢
  exact h

theorem outer_lower_window (y : ℝ) (hy : y ∈ Icc (36:ℝ) 40) :
    (1/300 : ℝ) ≤ -CollatzCoarseCore.g y := by
  have ht0 : 0 ≤ (y-36)/4 := by linarith [hy.1]
  have ht1 : (y-36)/4 ≤ 1 := by linarith [hy.2]
  have hb := CollatzCoarseCore.bernstein3_nonneg 130679 (659549/3) 254615 215775 ((y-36)/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
  have hid : CollatzCoarseCore.bernstein3 130679 (659549/3) 254615 215775 ((y-36)/4)=
      300*(-CollatzCoarseCore.N y)-CollatzCoarseCore.D y := by
    dsimp [CollatzCoarseCore.bernstein3,CollatzCoarseCore.N,CollatzCoarseCore.D]
    ring
  rw [hid] at hb
  have hd : 0 < CollatzCoarseCore.D y := by
    unfold CollatzCoarseCore.D
    apply sq_pos_of_pos
    linarith [hy.2]
  unfold CollatzCoarseCore.g
  rw [←neg_div]
  apply (le_div_iff₀ hd).2
  nlinarith

theorem inner_two_lower_window : 1/(24500*252^2 : ℝ) ≤ innerMoment 2 := by
  have h := integral_lower_window (fun z => innerBase z^2*weight z)
    0 5 (13/4) (33/10) ((1/252 : ℝ)^2*(1/1225))
    (by norm_num) (by norm_num) (by norm_num) (inner_integrable 2)
    (by
      intro z hz
      have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (weight_positive z h7)))
    (by
      intro z hz
      have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
      have hb : (1/252 : ℝ) ≤ innerBase z :=
        CollatzCoarseCore.lower_window_in_x z hz.1 hz.2
      have hprod := mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ innerBase z+1/252)
      have hb2 : (1/252 : ℝ)^2 ≤ innerBase z^2 := by nlinarith
      exact mul_le_mul hb2 (weight_lower z h7) (by norm_num) (by positivity))
  norm_num [innerMoment,innerMeasure] at h ⊢
  exact h

theorem outer_two_lower_window : 1/(4900*300^2 : ℝ) ≤ outerMoment 2 := by
  have h := integral_lower_window (fun z => outerBase z^2*weight z)
    5 7 6 (25/4) ((1/300 : ℝ)^2*(1/1225))
    (by norm_num) (by norm_num) (by norm_num) (outer_integrable 2)
    (by
      intro z hz
      have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (weight_positive z h7)))
    (by
      intro z hz
      have h7 : z ∈ Icc (0:ℝ) 7 := by constructor <;> linarith [hz.1,hz.2]
      have hl := mul_nonneg (by linarith [hz.1] : 0 ≤ z-6) (by linarith [hz.1] : 0 ≤ z+6)
      have hu := mul_nonneg (by linarith [hz.2] : 0 ≤ 25/4-z) (by linarith [hz.1] : 0 ≤ 25/4+z)
      have hb : (1/300 : ℝ) ≤ outerBase z := by
        exact outer_lower_window (z^2) ⟨by nlinarith,by nlinarith⟩
      have hprod := mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ outerBase z+1/300)
      have hb2 : (1/300 : ℝ)^2 ≤ outerBase z^2 := by nlinarith
      exact mul_le_mul hb2 (weight_lower z h7) (by norm_num) (by positivity))
  norm_num [outerMoment,outerMeasure] at h ⊢
  exact h

theorem inner_weak_seed : (1/7000000 : ℝ)*innerMoment 0 < innerMoment 2 := by
  have h0 := inner_zero_upper
  have h2 := inner_two_lower_window
  nlinarith

theorem outer_weak_seed : (1/800000 : ℝ)*outerMoment 0 < outerMoment 2 := by
  have h0 := outer_zero_upper
  have h2 := outer_two_lower_window
  nlinarith

theorem inner_weak_two_step (k : ℕ) :
    (1/7000000 : ℝ)*innerMoment k < innerMoment (k+2) :=
  inner_two_step_lower (1/7000000) inner_weak_seed k

theorem outer_weak_two_step (k : ℕ) :
    (1/7000000 : ℝ)*outerMoment k < outerMoment (k+2) := by
  have hs := outer_two_step_lower (1/800000) outer_weak_seed k
  have hp := outer_positive k
  nlinarith

theorem inner_bound (z : ℝ) (hz : z ∈ Icc (0:ℝ) 5) : innerBase z ≤ 1/250 := by
  have hu := mul_nonneg (by linarith [hz.2] : 0 ≤ 5-z) (by linarith [hz.1] : 0 ≤ 5+z)
  exact CollatzCoarseCore.g_inner_upper (z^2) (sq_nonneg _) (by nlinarith)

theorem outer_bound (z : ℝ) (hz : z ∈ Icc (5:ℝ) 7) : outerBase z ≤ 1/256 := by
  have hl := mul_nonneg (by linarith [hz.1] : 0 ≤ z-5) (by linarith [hz.1] : 0 ≤ z+5)
  have hu := mul_nonneg (by linarith [hz.2] : 0 ≤ 7-z) (by linarith [hz.1] : 0 ≤ 7+z)
  have h := CollatzCoarseCore.g_outer_lower (z^2) (by nlinarith) (by nlinarith)
  change -CollatzCoarseCore.g (z^2) ≤ 1/256
  linarith

theorem integral_moment_step_upper {μ : Measure ℝ} (f w : ℝ → ℝ) (u : ℝ) (k : ℕ)
    (hf : ∀ᵐ z ∂μ, 0 ≤ f z) (hw : ∀ᵐ z ∂μ, 0 ≤ w z)
    (hbound : ∀ᵐ z ∂μ, f z ≤ u)
    (h0 : Integrable (fun z => f z^k*w z) μ)
    (h1 : Integrable (fun z => f z^(k+1)*w z) μ) :
    (∫ z, f z^(k+1)*w z ∂μ) ≤ u*(∫ z, f z^k*w z ∂μ) := by
  have hpoint : ∀ᵐ z ∂μ, f z^(k+1)*w z ≤ u*(f z^k*w z) := by
    filter_upwards [hf,hw,hbound] with z hz hzw hzu
    have h := mul_le_mul_of_nonneg_right hzu (mul_nonneg (pow_nonneg hz k) hzw)
    calc
      f z^(k+1)*w z = f z*(f z^k*w z) := by rw [pow_succ]; ring
      _ ≤ u*(f z^k*w z) := h
  have h := MeasureTheory.integral_mono_ae h1 (h0.const_mul u) hpoint
  simpa only [MeasureTheory.integral_const_mul] using h

theorem inner_step_upper (k : ℕ) : innerMoment (k+1) ≤ (1/250 : ℝ)*innerMoment k := by
  apply integral_moment_step_upper innerBase weight (1/250) k
  · exact ae_restrict_of_forall_mem measurableSet_Icc inner_nonnegative
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro z hz
    exact le_of_lt (weight_positive z ⟨hz.1,by linarith [hz.2]⟩)
  · exact ae_restrict_of_forall_mem measurableSet_Icc inner_bound
  · exact inner_integrable k
  · exact inner_integrable (k+1)

theorem outer_step_upper (k : ℕ) : outerMoment (k+1) ≤ (1/256 : ℝ)*outerMoment k := by
  apply integral_moment_step_upper outerBase weight (1/256) k
  · exact ae_restrict_of_forall_mem measurableSet_Icc outer_nonnegative
  · apply ae_restrict_of_forall_mem measurableSet_Icc
    intro z hz
    exact le_of_lt (weight_positive z ⟨by linarith [hz.1],hz.2⟩)
  · exact ae_restrict_of_forall_mem measurableSet_Icc outer_bound
  · exact outer_integrable k
  · exact outer_integrable (k+1)

theorem inner_uniform_upper (k : ℕ) : innerMoment k ≤ (5/1176 : ℝ)*(1/250)^k := by
  induction k with
  | zero => simpa using inner_zero_upper
  | succ k ih =>
    have h := inner_step_upper k
    have hh := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/250)
    have heq : (1/250 : ℝ)*((5/1176)*(1/250)^k)=(5/1176)*(1/250)^(k+1) := by ring
    exact le_trans h (heq ▸ hh)

theorem outer_uniform_upper (k : ℕ) : outerMoment k ≤ (2/1176 : ℝ)*(1/256)^k := by
  induction k with
  | zero => simpa using outer_zero_upper
  | succ k ih =>
    have h := outer_step_upper k
    have hh := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/256)
    have heq : (1/256 : ℝ)*((2/1176)*(1/256)^k)=(2/1176)*(1/256)^(k+1) := by ring
    exact le_trans h (heq ▸ hh)


theorem normalized_weak_step_20000 (x xp C Cp : ℝ)
    (hC : 0 < C) (hCp : 512*C ≤ Cp) (hx : 0 < x)
    (hs : (1/7000000 : ℝ)*x < xp) :
    (1/20000 : ℝ)*(C*x) < Cp*xp := by
  have h := MomentRatios.scaled_step_lower x xp C Cp (1/7000000)
    hC hCp hx (by norm_num) hs
  have hn : (1/20000 : ℝ) < 512*(1/7000000) := by norm_num
  exact lt_trans (mul_lt_mul_of_pos_right hn (mul_pos hC hx)) h

theorem inner_cleared_step_lower (C : ℕ → ℝ) (hC : ∀ k, 0 < C k)
    (hscale : ∀ k, 512*C k ≤ C (k+2)) (k : ℕ) :
    (1/20000 : ℝ)*(C k*innerMoment k) < C (k+2)*innerMoment (k+2) :=
  normalized_weak_step_20000 _ _ _ _ (hC k) (hscale k) (inner_positive k) (inner_weak_two_step k)

theorem outer_cleared_step_lower (C : ℕ → ℝ) (hC : ∀ k, 0 < C k)
    (hscale : ∀ k, 512*C k ≤ C (k+2)) (k : ℕ) :
    (1/20000 : ℝ)*(C k*outerMoment k) < C (k+2)*outerMoment (k+2) :=
  normalized_weak_step_20000 _ _ _ _ (hC k) (hscale k) (outer_positive k) (outer_weak_two_step k)

theorem inner_cleared_uniform_upper (C : ℕ → ℝ)
    (hC : ∀ k, C k ≤ 70*(32:ℝ)^k) (k : ℕ) :
    C k*innerMoment k ≤ (25/84 : ℝ)*(16/125)^k := by
  calc
    C k*innerMoment k ≤ (70*(32:ℝ)^k)*((5/1176)*(1/250)^k) :=
      mul_le_mul (hC k) (inner_uniform_upper k) (le_of_lt (inner_positive k)) (by positivity)
    _ = (25/84 : ℝ)*((32:ℝ)*(1/250))^k := by rw [mul_pow]; ring
    _ = (25/84 : ℝ)*(16/125)^k := by norm_num

theorem outer_cleared_uniform_upper (C : ℕ → ℝ)
    (hC : ∀ k, C k ≤ 70*(32:ℝ)^k) (k : ℕ) :
    C k*outerMoment k ≤ (5/42 : ℝ)*(1/8)^k := by
  calc
    C k*outerMoment k ≤ (70*(32:ℝ)^k)*((2/1176)*(1/256)^k) :=
      mul_le_mul (hC k) (outer_uniform_upper k) (le_of_lt (outer_positive k)) (by positivity)
    _ = (5/42 : ℝ)*((32:ℝ)*(1/256))^k := by rw [mul_pow]; ring
    _ = (5/42 : ℝ)*(1/8)^k := by norm_num

end ActualCoreMoments
