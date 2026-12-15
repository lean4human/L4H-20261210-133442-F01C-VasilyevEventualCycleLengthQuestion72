import Mathlib
import ActualForms

/-! Sharper universal real norm; no integral or logarithmic measure is proved. -/
namespace EntrantEnhancement.Norm1258

def N (y : ℝ) : ℝ := y*(y-25)*(y-49)
def D (y : ℝ) : ℝ := (1225-y)^2
noncomputable def g (y : ℝ) : ℝ := N y / D y
def S (y : ℝ) : ℝ := 7503125-1553300*y+93097*y^2-1258*y^3

def bernstein (b0 b1 b2 b3 t : ℝ) : ℝ :=
 b0*(1-t)^3+3*b1*t*(1-t)^2+3*b2*t^2*(1-t)+b3*t^3

theorem bernstein_nonneg (b0 b1 b2 b3 t : ℝ)
 (h0 : 0≤b0) (h1 : 0≤b1) (h2 : 0≤b2) (h3 : 0≤b3)
 (ht0 : 0≤t) (ht1 : t≤1) : 0≤bernstein b0 b1 b2 b3 t := by
 have ht : 0≤1-t := by linarith
 unfold bernstein
 positivity

theorem piece0 (y : ℝ) (hlo : 0≤y) (hhi : y≤(25/4:ℝ)) : 0≤S y := by
 let t : ℝ := (y-0)/((25/4:ℝ)-0)
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(25/4:ℝ)-0)]
  linarith
 have hb := bernstein_nonneg 7503125 (12801250/3:ℝ) (35891875/16:ℝ) (35983125/32:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein 7503125 (12801250/3:ℝ) (35891875/16:ℝ) (35983125/32:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece1 (y : ℝ) (hlo : (25/4:ℝ)≤y) (hhi : y≤(75/8:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(25/4:ℝ))/((75/8:ℝ)-(25/4:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(75/8:ℝ)-(25/4:ℝ))]
  linarith
 have hb := bernstein_nonneg (35983125/32:ℝ) (36165625/64:ℝ) (89076875/384:ℝ) (22203125/256:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (35983125/32:ℝ) (36165625/64:ℝ) (89076875/384:ℝ) (22203125/256:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece2 (y : ℝ) (hlo : (75/8:ℝ)≤y) (hhi : y≤(325/32:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(75/8:ℝ))/((325/32:ℝ)-(75/8:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(325/32:ℝ)-(75/8:ℝ))]
  linarith
 have hb := bernstein_nonneg (22203125/256:ℝ) (154893125/3072:ℝ) (317684375/12288:ℝ) (203619375/16384:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (22203125/256:ℝ) (154893125/3072:ℝ) (317684375/12288:ℝ) (203619375/16384:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece3 (y : ℝ) (hlo : (325/32:ℝ)≤y) (hhi : y≤(675/64:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(325/32:ℝ))/((675/64:ℝ)-(325/32:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(675/64:ℝ)-(325/32:ℝ))]
  linarith
 have hb := bernstein_nonneg (203619375/16384:ℝ) (561836875/98304:ℝ) (351588125/196608:ℝ) (74955625/131072:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (203619375/16384:ℝ) (561836875/98304:ℝ) (351588125/196608:ℝ) (74955625/131072:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece4 (y : ℝ) (hlo : (675/64:ℝ)≤y) (hhi : y≤(2725/256:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(675/64:ℝ))/((2725/256:ℝ)-(675/64:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(2725/256:ℝ)-(675/64:ℝ))]
  linarith
 have hb := bernstein_nonneg (74955625/131072:ℝ) (421158125/1572864:ℝ) (279085625/2097152:ℝ) (1397829375/8388608:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (74955625/131072:ℝ) (421158125/1572864:ℝ) (279085625/2097152:ℝ) (1397829375/8388608:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece5 (y : ℝ) (hlo : (2725/256:ℝ)≤y) (hhi : y≤(1375/128:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(2725/256:ℝ))/((1375/128:ℝ)-(2725/256:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(1375/128:ℝ)-(2725/256:ℝ))]
  linarith
 have hb := bernstein_nonneg (1397829375/8388608:ℝ) (839658125/4194304:ℝ) (2529093125/6291456:ℝ) (808303125/1048576:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (1397829375/8388608:ℝ) (839658125/4194304:ℝ) (2529093125/6291456:ℝ) (808303125/1048576:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece6 (y : ℝ) (hlo : (1375/128:ℝ)≤y) (hhi : y≤(175/16:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(1375/128:ℝ))/((175/16:ℝ)-(1375/128:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(175/16:ℝ)-(1375/128:ℝ))]
  linarith
 have hb := bernstein_nonneg (808303125/1048576:ℝ) (593204375/393216:ℝ) (47753125/16384:ℝ) (10198125/2048:ℝ) t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (808303125/1048576:ℝ) (593204375/393216:ℝ) (47753125/16384:ℝ) (10198125/2048:ℝ) t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece7 (y : ℝ) (hlo : (175/16:ℝ)≤y) (hhi : y≤(25/2:ℝ)) : 0≤S y := by
 let t : ℝ := (y-(175/16:ℝ))/((25/2:ℝ)-(175/16:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<(25/2:ℝ)-(175/16:ℝ))]
  linarith
 have hb := bernstein_nonneg (10198125/2048:ℝ) (2751875/128:ℝ) (7698125/96:ℝ) 176250 t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein (10198125/2048:ℝ) (2751875/128:ℝ) (7698125/96:ℝ) 176250 t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem piece8 (y : ℝ) (hlo : (25/2:ℝ)≤y) (hhi : y≤25) : 0≤S y := by
 let t : ℝ := (y-(25/2:ℝ))/(25-(25/2:ℝ))
 have ht0 : 0≤t := by
  dsimp [t]
  exact div_nonneg (by linarith) (by norm_num)
 have ht1 : t≤1 := by
  dsimp [t]
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<25-(25/2:ℝ))]
  linarith
 have hb := bernstein_nonneg 176250 (11336875/12:ℝ) 4105000 7200000 t
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht0 ht1
 have heq : S y=bernstein 176250 (11336875/12:ℝ) 4105000 7200000 t := by
  dsimp [S,bernstein,t]
  ring
 rw [heq]
 exact hb

theorem S_nonneg (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : 0≤S y := by
 by_cases h0 : y≤(25/4:ℝ)
 · exact piece0 y (by linarith) h0
 by_cases h1 : y≤(75/8:ℝ)
 · exact piece1 y (by linarith) h1
 by_cases h2 : y≤(325/32:ℝ)
 · exact piece2 y (by linarith) h2
 by_cases h3 : y≤(675/64:ℝ)
 · exact piece3 y (by linarith) h3
 by_cases h4 : y≤(2725/256:ℝ)
 · exact piece4 y (by linarith) h4
 by_cases h5 : y≤(1375/128:ℝ)
 · exact piece5 y (by linarith) h5
 by_cases h6 : y≤(175/16:ℝ)
 · exact piece6 y (by linarith) h6
 by_cases h7 : y≤(25/2:ℝ)
 · exact piece7 y (by linarith) h7
 exact piece8 y (by linarith) hhi

theorem g_nonneg (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : 0≤g y := by
 unfold g N D
 apply div_nonneg
 · have hp := mul_nonneg hlo
    (mul_nonneg_of_nonpos_of_nonpos (by linarith : y-25≤0) (by linarith : y-49≤0))
   simpa [mul_assoc] using hp
 · positivity

theorem g_upper (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : g y≤5/1258 := by
 have hD : 0<D y := by unfold D; apply sq_pos_of_pos; linarith
 have hs := S_nonneg y hlo hhi
 have hid : S y=5*D y-1258*N y := by unfold S D N; ring
 rw [hid] at hs
 unfold g
 apply (div_le_iff₀ hD).mpr
 nlinarith

theorem g_abs (y : ℝ) (hlo : 0≤y) (hhi : y≤25) : |g y|≤5/1258 := by
 rw [abs_of_nonneg (g_nonneg y hlo hhi)]
 exact g_upper y hlo hhi


theorem cleared_error_base_lt :
 (74/25:ℝ)*Real.sqrt (2*(5/1258:ℝ)) < 33/125 := by
 let x : ℝ := Real.sqrt (2*(5/1258:ℝ))
 have hx : 0≤x := Real.sqrt_nonneg _
 have hs : x^2=2*(5/1258:ℝ) := Real.sq_sqrt (by norm_num)
 change (74/25:ℝ)*x<33/125
 nlinarith

theorem kappa_margin : (377:ℕ)^200*264^891 < 1000^891 := by decide +kernel

theorem onset_800_margin :
 (56000*(377:ℕ)^4)^200*20^891 < 9^200*10^4000 := by decide +kernel

end EntrantEnhancement.Norm1258
