import CoreSeeds
import LCM296
import Norm1258

/-! Actual parity-start errors for the regularized 74/25 LCM clearing. -/
namespace ActualSeed296
open ActualCoreMoments ActualCoreSeeds EffectiveLCM.Rational296

noncomputable def clearing (k : ℕ) : ℝ :=
  70 * (regularizedDenominator (2*k) : ℝ) * 2^k

theorem denominator_two : regularizedDenominator 2 = 8 := by decide +kernel

theorem denominator_four : regularizedDenominator 4 = 72 := by decide +kernel

theorem clearing_one : clearing 1 = 1120 := by
  norm_num [clearing, denominator_two]

theorem clearing_two : clearing 2 = 20160 := by
  norm_num [clearing, denominator_four]

theorem inner_seed_one : (1/4000 : ℝ) < 1120*innerMoment 1 := by
  rw [inner_one_eval]
  have h := log43_bounds.1
  norm_num at h
  nlinarith

theorem outer_seed_one : (1/4000 : ℝ) < 1120*outerMoment 1 := by
  rw [outer_one_eval]
  have h := log98_bounds.2
  norm_num at h
  nlinarith

theorem inner_seed_two : (1/4000 : ℝ) < 20160*innerMoment 2 := by
  rw [inner_two_eval]
  have h := log43_bounds.1
  norm_num at h
  nlinarith

theorem outer_seed_two : (1/4000 : ℝ) < 20160*outerMoment 2 := by
  rw [outer_two_eval]
  have h := log98_bounds.1
  norm_num at h
  nlinarith

theorem actual_inner_seed_one : (1/4000 : ℝ) < clearing 1*innerMoment 1 := by
  simpa only [clearing_one] using inner_seed_one

theorem actual_outer_seed_one : (1/4000 : ℝ) < clearing 1*outerMoment 1 := by
  simpa only [clearing_one] using outer_seed_one

theorem actual_inner_seed_two : (1/4000 : ℝ) < clearing 2*innerMoment 2 := by
  simpa only [clearing_two] using inner_seed_two

theorem actual_outer_seed_two : (1/4000 : ℝ) < clearing 2*outerMoment 2 := by
  simpa only [clearing_two] using outer_seed_two

theorem actual_inner_parity_seeds (k : ℕ) (hk : k=1 ∨ k=2) :
    (1/4000 : ℝ) < clearing k*innerMoment k := by
  rcases hk with rfl | rfl
  · exact actual_inner_seed_one
  · exact actual_inner_seed_two

theorem actual_outer_parity_seeds (k : ℕ) (hk : k=1 ∨ k=2) :
    (1/4000 : ℝ) < clearing k*outerMoment k := by
  rcases hk with rfl | rfl
  · exact actual_outer_seed_one
  · exact actual_outer_seed_two

end ActualSeed296
