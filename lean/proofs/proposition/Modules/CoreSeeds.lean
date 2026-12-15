import Mathlib
import CoreMoments
import ActualEvaluation

open MeasureTheory Set ActualCoreMoments
namespace ActualCoreSeeds

noncomputable def logRatio (z : ℝ) := Real.log (35+z)-Real.log (35-z)
noncomputable def poleDiff (j : ℕ) (z : ℝ) := ((35+z)^j)⁻¹-((35-z)^j)⁻¹
noncomputable def phi0 (z : ℝ) := (1/70 : ℝ)*logRatio z
noncomputable def phi1 (z : ℝ) := -z+(2269/70 : ℝ)*logRatio z+
  666*poleDiff 1 z-2520*poleDiff 2 z
noncomputable def phi2 (z : ℝ) := -5977*z-(1/3 : ℝ)*z^3+
  (13096801/70 : ℝ)*logRatio z+4257000*poleDiff 1 z-
  30316860*poleDiff 2 z+165110400*poleDiff 3 z-444528000*poleDiff 4 z

theorem hasDerivAt_logRatio (z : ℝ) (hp : 35+z ≠ 0) (hm : 35-z ≠ 0) :
    HasDerivAt logRatio ((35+z)⁻¹+(35-z)⁻¹) z := by
  have hp' : HasDerivAt (fun t : ℝ => 35+t) 1 z := (hasDerivAt_id z).const_add 35
  have hm' : HasDerivAt (fun t : ℝ => 35-t) (-1) z := (hasDerivAt_id z).const_sub 35
  refine ((hp'.log hp).sub (hm'.log hm)).congr_deriv (Eq.symm ?_)
  ring

theorem hasDerivAt_poleDiff (j : ℕ) (z : ℝ) (hp : 35+z ≠ 0) (hm : 35-z ≠ 0) :
    HasDerivAt (poleDiff j)
      (-(j:ℝ)*((35+z)^(j-1)/((35+z)^j)^2+(35-z)^(j-1)/((35-z)^j)^2)) z := by
  have hp' : HasDerivAt (fun t : ℝ => 35+t) 1 z := (hasDerivAt_id z).const_add 35
  have hm' : HasDerivAt (fun t : ℝ => 35-t) (-1) z := (hasDerivAt_id z).const_sub 35
  have h1 := (hp'.pow j).inv (pow_ne_zero j hp)
  have h2 := (hm'.pow j).inv (pow_ne_zero j hm)
  refine (h1.sub h2).congr_deriv (Eq.symm ?_)
  try dsimp
  ring

theorem derivative_phi0 (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) :
    HasDerivAt phi0 (innerBase z^0*weight z) z := by
  have hp : 35+z ≠ 0 := by linarith [hz.1]
  have hm : 35-z ≠ 0 := by linarith [hz.2]
  have h := (hasDerivAt_logRatio z hp hm).const_mul (1/70 : ℝ)
  refine h.congr_deriv (Eq.symm ?_)
  · dsimp [weight]
    rw [show 1225-z^2=(35+z)*(35-z) by ring]
    field_simp [hp,hm]
    ring

theorem derivative_phi1 (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) :
    HasDerivAt phi1 (innerBase z^1*weight z) z := by
  have hp : 35+z ≠ 0 := by linarith [hz.1]
  have hm : 35-z ≠ 0 := by linarith [hz.2]
  have h := (((hasDerivAt_id z).neg.add
    ((hasDerivAt_logRatio z hp hm).const_mul (2269/70 : ℝ))).add
    ((hasDerivAt_poleDiff 1 z hp hm).const_mul 666)).sub
    ((hasDerivAt_poleDiff 2 z hp hm).const_mul 2520)
  refine h.congr_deriv (Eq.symm ?_)
  · norm_num [innerBase,weight,CollatzCoarseCore.g,CollatzCoarseCore.N,CollatzCoarseCore.D]
    rw [show 1225-z^2=(35+z)*(35-z) by ring]
    field_simp [hp,hm]
    ring

theorem derivative_phi2 (z : ℝ) (hz : z ∈ Icc (0:ℝ) 7) :
    HasDerivAt phi2 (innerBase z^2*weight z) z := by
  have hp : 35+z ≠ 0 := by linarith [hz.1]
  have hm : 35-z ≠ 0 := by linarith [hz.2]
  have h := (((((((hasDerivAt_id z).const_mul (-5977)).sub
    (((hasDerivAt_id z).pow 3).const_mul (1/3 : ℝ))).add
    ((hasDerivAt_logRatio z hp hm).const_mul (13096801/70 : ℝ))).add
    ((hasDerivAt_poleDiff 1 z hp hm).const_mul 4257000)).sub
    ((hasDerivAt_poleDiff 2 z hp hm).const_mul 30316860)).add
    ((hasDerivAt_poleDiff 3 z hp hm).const_mul 165110400)).sub
    ((hasDerivAt_poleDiff 4 z hp hm).const_mul 444528000)
  refine h.congr_deriv (Eq.symm ?_)
  · norm_num [innerBase,weight,CollatzCoarseCore.g,CollatzCoarseCore.N,CollatzCoarseCore.D]
    rw [show 1225-z^2=(35+z)*(35-z) by ring]
    field_simp [hp,hm]
    ring


theorem inner_FTC (k : ℕ) (Φ : ℝ → ℝ)
    (hΦ : ∀ z ∈ Icc (0:ℝ) 7, HasDerivAt Φ (innerBase z^k*weight z) z) :
    innerMoment k=Φ 5-Φ 0 := by
  change (∫ z in Icc (0:ℝ) 5, innerBase z^k*weight z)=Φ 5-Φ 0
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 5)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro z hz
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 5)] at hz
    exact hΦ z ⟨hz.1,by linarith [hz.2]⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 5)).2
      (inner_integrable k)

theorem outer_FTC (k : ℕ) (Φ : ℝ → ℝ)
    (hΦ : ∀ z ∈ Icc (0:ℝ) 7, HasDerivAt Φ (innerBase z^k*weight z) z) :
    outerMoment k=(-1:ℝ)^k*(Φ 7-Φ 5) := by
  have hid (z : ℝ) : outerBase z^k*weight z=(-1:ℝ)^k*(innerBase z^k*weight z) := by
    unfold outerBase
    rw [neg_pow]
    ring
  unfold outerMoment outerMeasure
  simp_rw [hid]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (5:ℝ) ≤ 7)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro z hz
    rw [uIcc_of_le (by norm_num : (5:ℝ) ≤ 7)] at hz
    exact hΦ z ⟨by linarith [hz.1],hz.2⟩
  · have hs : Icc (5:ℝ) 7 ⊆ Icc (0:ℝ) 7 := by
      intro z hz; exact ⟨by linarith [hz.1],hz.2⟩
    exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (((inner_continuous.mono hs).pow k).mul (weight_continuous.mono hs))

theorem logRatio_zero : logRatio 0=0 := by simp [logRatio]

theorem logRatio_five : logRatio 5=Real.log ((4:ℝ)/3) := by
  unfold logRatio
  norm_num
  rw [←Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem logRatio_difference : logRatio 7-logRatio 5=Real.log ((9:ℝ)/8) := by
  have h7 : logRatio 7=Real.log ((3:ℝ)/2) := by
    unfold logRatio
    norm_num
    rw [←Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h7,logRatio_five,←Real.log_div (by norm_num) (by norm_num)]
  norm_num

theorem inner_zero_eval : innerMoment 0=(1/70:ℝ)*Real.log ((4:ℝ)/3) := by
  rw [inner_FTC 0 phi0 derivative_phi0]
  norm_num [phi0,logRatio_zero,logRatio_five]

theorem inner_one_eval : innerMoment 1=(2269/70:ℝ)*Real.log ((4:ℝ)/3)-373/40 := by
  rw [inner_FTC 1 phi1 derivative_phi1]
  norm_num [phi1,poleDiff,logRatio_zero,logRatio_five]
  ring

theorem inner_two_eval : innerMoment 2=(13096801/70:ℝ)*Real.log ((4:ℝ)/3)-25835759/480 := by
  rw [inner_FTC 2 phi2 derivative_phi2]
  norm_num [phi2,poleDiff,logRatio_zero,logRatio_five]
  ring

theorem outer_zero_eval : outerMoment 0=(1/70:ℝ)*Real.log ((9:ℝ)/8) := by
  rw [outer_FTC 0 phi0 derivative_phi0]
  norm_num [phi0]
  nlinarith [logRatio_difference]

theorem outer_one_eval : outerMoment 1=(1069/280:ℝ)-(2269/70)*Real.log ((9:ℝ)/8) := by
  rw [outer_FTC 1 phi1 derivative_phi1]
  norm_num [phi1,poleDiff]
  nlinarith [logRatio_difference]

theorem outer_two_eval : outerMoment 2=(13096801/70:ℝ)*Real.log ((9:ℝ)/8)-74043887/3360 := by
  rw [outer_FTC 2 phi2 derivative_phi2]
  norm_num [phi2,poleDiff]
  nlinarith [logRatio_difference]


theorem log43_bounds :
    (28768207245178092743/10^20 : ℝ) ≤ Real.log ((4:ℝ)/3) ∧
    Real.log ((4:ℝ)/3) ≤ (28768207245178092745/10^20 : ℝ) := by
  have hl := Real.sum_range_le_log_div (x := (1:ℝ)/7) (by norm_num) (by norm_num) 12
  have hu := Real.log_div_le_sum_range_add (x := (1:ℝ)/7) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem log98_bounds :
    (11778303565638345453/10^20 : ℝ) ≤ Real.log ((9:ℝ)/8) ∧
    Real.log ((9:ℝ)/8) ≤ (11778303565638345455/10^20 : ℝ) := by
  have hl := Real.sum_range_le_log_div (x := (1:ℝ)/17) (by norm_num) (by norm_num) 8
  have hu := Real.log_div_le_sum_range_add (x := (1:ℝ)/17) (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem inner_strong_seed : (1/153000 : ℝ)*innerMoment 0 < innerMoment 2 := by
  rw [inner_zero_eval,inner_two_eval]
  have h := log43_bounds.1
  norm_num at h
  nlinarith

theorem outer_strong_seed : (1/153000 : ℝ)*outerMoment 0 < outerMoment 2 := by
  rw [outer_zero_eval,outer_two_eval]
  have h := log98_bounds.1
  norm_num at h
  nlinarith

theorem inner_sharp_seed : (65705/10^10 : ℝ)*innerMoment 0 < innerMoment 2 := by
  rw [inner_zero_eval,inner_two_eval]
  have h := log43_bounds.1
  norm_num at h
  nlinarith

theorem outer_sharp_seed : (65705/10^10 : ℝ)*outerMoment 0 < outerMoment 2 := by
  rw [outer_zero_eval,outer_two_eval]
  have h := log98_bounds.1
  norm_num at h
  nlinarith

theorem inner_strong_two_step (k : ℕ) :
    (1/153000 : ℝ)*innerMoment k < innerMoment (k+2) :=
  inner_two_step_lower (1/153000) inner_strong_seed k

theorem outer_strong_two_step (k : ℕ) :
    (1/153000 : ℝ)*outerMoment k < outerMoment (k+2) :=
  outer_two_step_lower (1/153000) outer_strong_seed k

theorem inner_cleared_step_lower_300 (C : ℕ → ℝ) (hC : ∀ k, 0 < C k)
    (hscale : ∀ k, 512*C k ≤ C (k+2)) (k : ℕ) :
    (1/300 : ℝ)*(C k*innerMoment k) < C (k+2)*innerMoment (k+2) :=
  MomentRatios.normalized_step_300 _ _ _ _ (hC k) (hscale k) (inner_positive k) (inner_strong_two_step k)

theorem outer_cleared_step_lower_300 (C : ℕ → ℝ) (hC : ∀ k, 0 < C k)
    (hscale : ∀ k, 512*C k ≤ C (k+2)) (k : ℕ) :
    (1/300 : ℝ)*(C k*outerMoment k) < C (k+2)*outerMoment (k+2) :=
  MomentRatios.normalized_step_300 _ _ _ _ (hC k) (hscale k) (outer_positive k) (outer_strong_two_step k)

theorem inner_parity_seed_n2 : (1/2000 : ℝ) < 2240*innerMoment 1 := by
  rw [inner_one_eval]
  have h := log43_bounds.1
  norm_num at h
  nlinarith

theorem outer_parity_seed_n2 : (1/2000 : ℝ) < 2240*outerMoment 1 := by
  rw [outer_one_eval]
  have h := log98_bounds.2
  norm_num at h
  nlinarith

theorem inner_parity_seed_n4 : (1/2000 : ℝ) < 70560*innerMoment 2 := by
  rw [inner_two_eval]
  have h := log43_bounds.1
  norm_num at h
  nlinarith

theorem outer_parity_seed_n4 : (1/2000 : ℝ) < 70560*outerMoment 2 := by
  rw [outer_two_eval]
  have h := log98_bounds.1
  norm_num at h
  nlinarith

end ActualCoreSeeds
