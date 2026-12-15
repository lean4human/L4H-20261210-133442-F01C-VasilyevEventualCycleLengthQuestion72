import Data4

namespace FiniteInhomogeneous.Assembly4
open FiniteInhomogeneous FiniteInhomogeneous.Data4


theorem checked_band (b : Band) (hb : b∈bands) : wideBandValid config 4 b=true :=
  List.all_eq_true.mp all_bands_valid b hb

theorem finite_inhomogeneous_covered (p x y : ℤ)
    (hlo : 4 ≤ max x.natAbs y.natAbs)
    (hcut : max x.natAbs y.natAbs ≤ endBound 4 bands) :
    1/((max x.natAbs y.natAbs:ℕ):ℝ)^4 ≤
      |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  obtain ⟨b,hb,hL,hU⟩ := coverage_of_chain bands 4 (by decide) chain_valid
    (max x.natAbs y.natAbs) hlo hcut
  exact wide_band_lower config 4 b config_scale_pos actual_log_enclosures
    (checked_band b hb) p x y (max x.natAbs y.natAbs) rfl hL hU

theorem finite_inhomogeneous (p x y : ℤ)
    (hlo : 4 ≤ max x.natAbs y.natAbs)
    (hcut : max x.natAbs y.natAbs ≤ 10^500) :
    1/((max x.natAbs y.natAbs:ℕ):ℝ)^4 ≤
      |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| :=
  finite_inhomogeneous_covered p x y hlo (hcut.trans cutoff_covered)

theorem finite_inhomogeneous_800 (p x y : ℤ)
    (hlo : 4 ≤ max x.natAbs y.natAbs)
    (hcut : max x.natAbs y.natAbs ≤ 10^800) :
    1/((max x.natAbs y.natAbs:ℕ):ℝ)^4 ≤
      |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| :=
  finite_inhomogeneous_covered p x y hlo (hcut.trans cutoff800_covered)

theorem height_two_bound (p x y : ℤ) (hH : max x.natAbs y.natAbs=2) :
    1/(16:ℝ) ≤ |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  have hp : 0 < max x.natAbs y.natAbs := by omega
  have hu : max x.natAbs y.natAbs ≤ smallTwo.upper := by change _ ≤ 2;omega
  exact rational_lower config smallTwo config_scale_pos actual_log_enclosures smallTwo_valid p x y hp hu

theorem height_three_bound (p x y : ℤ) (hH : max x.natAbs y.natAbs=3) :
    1/(110:ℝ) ≤ |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  have hp : 0 < max x.natAbs y.natAbs := by omega
  have hu : max x.natAbs y.natAbs ≤ smallThree.upper := by change _ ≤ 3;omega
  exact rational_lower config smallThree config_scale_pos actual_log_enclosures smallThree_valid p x y hp hu

theorem finite_inhomogeneous_of_height (p x y : ℤ) (H : ℕ)
    (hH : H=max x.natAbs y.natAbs) (hlo : 4 ≤ H) (hcut : H ≤ 10^500) :
    1/(H:ℝ)^4 ≤ |(p:ℝ)+(x:ℝ)*Real.log 2+(y:ℝ)*Real.log 3| := by
  subst H
  exact finite_inhomogeneous p x y hlo hcut


end FiniteInhomogeneous.Assembly4
