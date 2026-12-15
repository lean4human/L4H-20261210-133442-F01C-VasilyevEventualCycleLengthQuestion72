import Core296Errors
import Assembly4

namespace Global4480.BasisPhase

abbrev first (a b : ℤ) : ℤ := 2*a+3*b
abbrev second (a b : ℤ) : ℤ := a+2*b
abbrev height (a b : ℤ) : ℕ := max a.natAbs b.natAbs

theorem first_inverse (a b : ℤ) : 2*first a b-3*second a b=a := by
  unfold first second
  ring

theorem second_inverse (a b : ℤ) : -first a b+2*second a b=b := by
  unfold first second
  ring

theorem log43 : Real.log ((4:ℝ)/3)=2*Real.log 2-Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]
  norm_num

theorem log98 : Real.log ((9:ℝ)/8)=2*Real.log 3-3*Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num),show (9:ℝ)=(3:ℝ)^2 by norm_num,
    show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow,Real.log_pow]
  norm_num

theorem logarithm_basis (a b : ℤ) :
    (a:ℝ)*Real.log 2+(b:ℝ)*Real.log 3=
      (first a b:ℝ)*Real.log ((4:ℝ)/3)+(second a b:ℝ)*Real.log ((9:ℝ)/8) := by
  rw [log43,log98]
  unfold first second
  push_cast
  ring

theorem transformed_height_le_five (a b : ℤ) :
    height (first a b) (second a b)≤5*height a b := by
  have ha := le_max_left a.natAbs b.natAbs
  have hb := le_max_right a.natAbs b.natAbs
  have hx : (first a b).natAbs≤2*a.natAbs+3*b.natAbs := by
    calc
      _≤(2*a).natAbs+(3*b).natAbs := Int.natAbs_add_le _ _
      _=_ := by simp only [Int.natAbs_mul];norm_num
  have hy : (second a b).natAbs≤a.natAbs+2*b.natAbs := by
    calc
      _≤a.natAbs+(2*b).natAbs := Int.natAbs_add_le _ _
      _=_ := by simp only [Int.natAbs_mul];norm_num
  unfold height
  apply max_le <;> omega

theorem original_height_le_five (a b : ℤ) :
    height a b≤5*height (first a b) (second a b) := by
  have hx := le_max_left (first a b).natAbs (second a b).natAbs
  have hy := le_max_right (first a b).natAbs (second a b).natAbs
  have ha : a.natAbs≤2*(first a b).natAbs+3*(second a b).natAbs := by
    calc
      _=(2*first a b-3*second a b).natAbs := by rw [first_inverse]
      _≤(2*first a b).natAbs+(3*second a b).natAbs := Int.natAbs_sub_le _ _
      _=_ := by simp only [Int.natAbs_mul];norm_num
  have hb : b.natAbs≤(first a b).natAbs+2*(second a b).natAbs := by
    calc
      _=(-first a b+2*second a b).natAbs := by rw [second_inverse]
      _≤(-first a b).natAbs+(2*second a b).natAbs := Int.natAbs_add_le _ _
      _=_ := by simp only [Int.natAbs_neg,Int.natAbs_mul];norm_num
  unfold height
  apply max_le <;> omega

theorem transformed_height_positive (a b : ℤ) (hH : 1≤height a b) :
    0<height (first a b) (second a b) := by
  have h := original_height_le_five a b
  omega

theorem transformed_height_large (a b : ℤ) (hH : 10000≤height a b) :
    2000≤height (first a b) (second a b) := by
  have h := original_height_le_five a b
  omega

theorem transformed_height_real_le (a b : ℤ) :
    (height (first a b) (second a b):ℝ)≤5*(height a b:ℝ) := by
  exact_mod_cast transformed_height_le_five a b

theorem original_height_real_le (a b : ℤ) :
    (height a b:ℝ)≤5*(height (first a b) (second a b):ℝ) := by
  exact_mod_cast original_height_le_five a b

theorem height_real_eq (a b : ℤ) :
    (height a b:ℝ)=max |(a:ℝ)| |(b:ℝ)| := by
  simp only [height,Nat.cast_max,Nat.cast_natAbs,Int.cast_abs]

theorem transformed_height_large_strict (a b : ℤ) (hH : 10000<height a b) :
    2000<height (first a b) (second a b) := by
  have h := original_height_le_five a b
  omega

theorem abs_add_of_product_nonnegative (u v : ℝ) (h : 0≤u*v) :
    |u+v|=|u| +|v| := by
  apply (abs_add_eq_add_abs_iff u v).mpr
  by_cases hu : 0≤u
  · by_cases hv : 0≤v
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨by nlinarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by nlinarith⟩

noncomputable def parityBase (x y : ℤ) : ℕ := if 0≤x*y then 2 else 1

theorem parityBase_cases (x y : ℤ) : parityBase x y=1 ∨ parityBase x y=2 := by
  unfold parityBase
  split_ifs <;> simp

theorem sampled_sign (x y : ℤ) (j : ℕ) :
    (-1:ℝ)^(parityBase x y+2*j)=if 0≤x*y then 1 else -1 := by
  unfold parityBase
  split_ifs <;> simp [pow_add,pow_mul]

theorem actual_weighted_phase (x y : ℤ) (j : ℕ) :
    |(x:ℝ)*ActualCore296.innerError (parityBase x y+2*j)+
      (y:ℝ)*ActualCore296.outerError (parityBase x y+2*j)|=
      |(x:ℝ)| *|ActualCore296.innerError (parityBase x y+2*j)| +
        |(y:ℝ)| *|ActualCore296.outerError (parityBase x y+2*j)| := by
  let k := parityBase x y+2*j
  have hi := (ActualCore296.inner_positive k).le
  have ho := ActualCore296.outer_sign k
  have hs : (-1:ℝ)^k=if 0≤x*y then 1 else -1 := sampled_sign x y j
  have hprod : 0≤((x:ℝ)*ActualCore296.innerError k)*((y:ℝ)*ActualCore296.outerError k) := by
    by_cases hxy : 0≤x*y
    · have hxyR : 0≤(x:ℝ)*(y:ℝ) := by exact_mod_cast hxy
      rw [hs,if_pos hxy,one_mul] at ho
      calc
        _=((x:ℝ)*(y:ℝ))*(ActualCore296.innerError k*ActualCore296.outerError k) := by ring
        _≥0 := mul_nonneg hxyR (mul_nonneg hi ho.le)
    · have hxyR : (x:ℝ)*(y:ℝ)≤0 := by
        have hh : x*y≤0 := by omega
        exact_mod_cast hh
      rw [hs,if_neg hxy] at ho
      have honeg : ActualCore296.outerError k≤0 := by linarith
      calc
        _=((x:ℝ)*(y:ℝ))*(ActualCore296.innerError k*ActualCore296.outerError k) := by ring
        _≥0 := mul_nonneg_of_nonpos_of_nonpos hxyR (mul_nonpos_of_nonneg_of_nonpos hi honeg)
  simpa only [abs_mul] using abs_add_of_product_nonnegative
    ((x:ℝ)*ActualCore296.innerError k) ((y:ℝ)*ActualCore296.outerError k) hprod

end Global4480.BasisPhase
