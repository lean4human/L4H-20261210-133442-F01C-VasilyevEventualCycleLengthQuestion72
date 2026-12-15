import Mathlib
import DerivativeBridge

/-! Actual integer-polynomial scaled coefficient divisibility.
No Laurent coefficient, partial-fraction integral or global log bound is proved. -/
namespace RhinEnhancement.CoefficientClearing
open Polynomial

noncomputable def core : ℤ[X] :=
 (X^2-70*X+1176)*(X^2-70*X+1200)*(X^2-70*X+1225)

theorem scaled_coeff_dvd (P : ℤ[X]) (t d : ℤ)
 (h : C d ∣ P.comp (C t*X)) (j : ℕ) : d ∣ P.coeff j*t^j := by
 simpa only [Polynomial.comp_C_mul_X_coeff] using
  (Polynomial.C_dvd_iff_dvd_coeff d (P.comp (C t*X))).mp h j

theorem scaled_power_dvd (P : ℤ[X]) (t d : ℤ)
 (h : C d ∣ P.comp (C t*X)) (k : ℕ) :
 C (d^k) ∣ (P^k).comp (C t*X) := by
 rcases h with ⟨Q,hQ⟩
 refine ⟨Q^k,?_⟩
 simp only [Polynomial.pow_comp,hQ,mul_pow,map_pow]

theorem scaled_power_coeff_dvd (P : ℤ[X]) (t d : ℤ)
 (h : C d ∣ P.comp (C t*X)) (k j : ℕ) :
 d^k ∣ (P^k).coeff j*t^j :=
 scaled_coeff_dvd (P^k) t (d^k) (scaled_power_dvd P t d h k) j

theorem core_eight_factorization : core.comp (C 8*X)=
 C 128*((8*X^2-70*X+147)*(4*X^2-35*X+75)*(64*X^2-560*X+1225)) := by
 norm_num [core,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
  Polynomial.add_comp,Polynomial.X_comp]
 ring

theorem core_three_factorization : core.comp (C 3*X)=
 C 9*((3*X^2-70*X+392)*(3*X^2-70*X+400)*(9*X^2-210*X+1225)) := by
 norm_num [core,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
  Polynomial.add_comp,Polynomial.X_comp]
 ring

theorem core_five_factorization : core.comp (C 5*X)=
 C 625*((25*X^2-350*X+1176)*(X^2-14*X+48)*(X^2-14*X+49)) := by
 norm_num [core,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
  Polynomial.add_comp,Polynomial.X_comp]
 ring

theorem core_seven_factorization : core.comp (C 7*X)=
 C 2401*((X^2-10*X+24)*(49*X^2-490*X+1200)*(X^2-10*X+25)) := by
 norm_num [core,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
  Polynomial.add_comp,Polynomial.X_comp]
 ring

theorem core_eight_dvd : C (128:ℤ) ∣ core.comp (C 8*X) :=
 ⟨_,core_eight_factorization⟩
theorem core_three_dvd : C (9:ℤ) ∣ core.comp (C 3*X) :=
 ⟨_,core_three_factorization⟩
theorem core_five_dvd : C (625:ℤ) ∣ core.comp (C 5*X) :=
 ⟨_,core_five_factorization⟩
theorem core_seven_dvd : C (2401:ℤ) ∣ core.comp (C 7*X) :=
 ⟨_,core_seven_factorization⟩

theorem core_dyadic_coeff (k j : ℕ) :
 (2:ℤ)^(7*k) ∣ (core^k).coeff j*(2:ℤ)^(3*j) := by
 have h := scaled_power_coeff_dvd core 8 128 core_eight_dvd k j
 convert h using 1 <;> norm_num [pow_mul]

theorem core_ternary_coeff (k j : ℕ) :
 (3:ℤ)^(2*k) ∣ (core^k).coeff j*(3:ℤ)^j := by
 have h := scaled_power_coeff_dvd core 3 9 core_three_dvd k j
 convert h using 1
 norm_num [pow_mul]

theorem core_five_coeff (k j : ℕ) :
 (5:ℤ)^(4*k) ∣ (core^k).coeff j*(5:ℤ)^j := by
 have h := scaled_power_coeff_dvd core 5 625 core_five_dvd k j
 convert h using 1
 norm_num [pow_mul]

theorem core_seven_coeff (k j : ℕ) :
 (7:ℤ)^(4*k) ∣ (core^k).coeff j*(7:ℤ)^j := by
 have h := scaled_power_coeff_dvd core 7 2401 core_seven_dvd k j
 convert h using 1
 norm_num [pow_mul]

noncomputable def scaledCore : ℤ[X] :=
 (600*X^2-50*X+1)*(588*X^2-49*X+1)*(576*X^2-48*X+1)

theorem core_840_factorization : core.comp (C 840*X)=C 1728720000*scaledCore := by
 norm_num [core,scaledCore,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
  Polynomial.add_comp,Polynomial.X_comp]
 ring

theorem scaled_power_coeff_identity (P Q : ℤ[X]) (t d : ℤ)
 (h : P.comp (C t*X)=C d*Q) (k j : ℕ) :
 (P^k).coeff j*t^j=d^k*(Q^k).coeff j := by
 have hp : (P^k).comp (C t*X)=C (d^k)*Q^k := by
  simp only [Polynomial.pow_comp,h,mul_pow,map_pow]
 have hc := congrArg (fun R : ℤ[X] => R.coeff j) hp
 simpa only [Polynomial.comp_C_mul_X_coeff,Polynomial.coeff_C_mul] using hc

theorem core_840_coeff_identity (k j : ℕ) :
 (core^k).coeff j*(840:ℤ)^j=(1728720000:ℤ)^k*(scaledCore^k).coeff j :=
 scaled_power_coeff_identity core scaledCore 840 1728720000 core_840_factorization k j

theorem balanced_content (k : ℕ) :
 (2:ℚ)^k*(1728720000:ℚ)^k=(70:ℚ)^(2*k)*(840:ℚ)^(2*k) := by
 calc
  _=(2*1728720000:ℚ)^k := (mul_pow _ _ _).symm
  _=((70*840:ℚ)^2)^k := by norm_num
  _=(70*840:ℚ)^(2*k) := (pow_mul _ _ _).symm
  _=_ := mul_pow _ _ _

theorem normalized_pole_term (k l1 j j0 : ℕ)
 (hindex : j+j0+l1=2*k) (a b : ℚ)
 (hcoeff : a*(840:ℚ)^j=(1728720000:ℚ)^k*b) :
 (70*(2:ℚ)^k)*a/((70:ℚ)^(2*k+1+j0)*(840:ℚ)^l1)=b*(12:ℚ)^j0 := by
 have hp : (12:ℚ)^j0*((70:ℚ)^(2*k+1+j0)*(840:ℚ)^l1)*(840:ℚ)^j =
   70*((70:ℚ)^(2*k)*(840:ℚ)^(2*k)) := by
  calc
   _=(70:ℚ)^(2*k+1)*(((70*12:ℚ)^j0)*(840:ℚ)^(j+l1)) := by
    simp only [pow_add,mul_pow]
    ring
   _=(70:ℚ)^(2*k+1)*((840:ℚ)^j0*(840:ℚ)^(j+l1)) := by norm_num
   _=(70:ℚ)^(2*k+1)*(840:ℚ)^(j0+(j+l1)) := by rw [←pow_add]
   _=(70:ℚ)^(2*k+1)*(840:ℚ)^(2*k) := by
    have hi : j0+(j+l1)=2*k := by omega
    rw [hi]
   _=70*((70:ℚ)^(2*k)*(840:ℚ)^(2*k)) := by
    rw [pow_succ]
    ring
 apply (div_eq_iff (by positivity : (70:ℚ)^(2*k+1+j0)*(840:ℚ)^l1≠0)).mpr
 apply (mul_right_inj' (by positivity : (840:ℚ)^j≠0)).mp
 calc
  _=70*(2:ℚ)^k*(a*(840:ℚ)^j) := by ring
  _=70*(2:ℚ)^k*((1728720000:ℚ)^k*b) := by rw [hcoeff]
  _=70*((2:ℚ)^k*(1728720000:ℚ)^k)*b := by ring
  _=70*((70:ℚ)^(2*k)*(840:ℚ)^(2*k))*b := by rw [balanced_content]
  _=b*(70*((70:ℚ)^(2*k)*(840:ℚ)^(2*k))) := by ring
  _=b*((12:ℚ)^j0*((70:ℚ)^(2*k+1+j0)*(840:ℚ)^l1)*(840:ℚ)^j) := by rw [hp]
  _=_ := by ring

noncomputable def poleCoefficient (k l : ℕ) : ℚ :=
 ∑ j ∈ Finset.range (2*k+1-l+1),
  ((core^k).coeff j:ℚ)*(Nat.choose (2*k+(2*k+1-l-j)) (2*k+1-l-j):ℚ)/
   (70:ℚ)^(2*k+1+(2*k+1-l-j))

noncomputable def poleInteger (k l : ℕ) : ℤ :=
 ∑ j ∈ Finset.range (2*k+1-l+1),
  (scaledCore^k).coeff j*(Nat.choose (2*k+(2*k+1-l-j)) (2*k+1-l-j):ℤ)*
   (12:ℤ)^(2*k+1-l-j)

theorem normalized_pole_coefficient (k l : ℕ) (hl1 : 1≤l) (hl : l≤2*k+1) :
 (70*(2:ℚ)^k)*poleCoefficient k l/(840:ℚ)^(l-1)=(poleInteger k l:ℚ) := by
 simp only [poleCoefficient,poleInteger,Finset.mul_sum,Finset.sum_div,Int.cast_sum]
 apply Finset.sum_congr rfl
 intro j hj
 have hjle : j≤2*k+1-l := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
 have hi : j+(2*k+1-l-j)+(l-1)=2*k := by omega
 have hc : ((core^k).coeff j:ℚ)*(840:ℚ)^j=
   (1728720000:ℚ)^k*((scaledCore^k).coeff j:ℚ) := by
  exact_mod_cast core_840_coeff_identity k j
 have ht := normalized_pole_term k (l-1) j (2*k+1-l-j) hi
  ((core^k).coeff j:ℚ) ((scaledCore^k).coeff j:ℚ) hc
 calc
  _=((70*(2:ℚ)^k)*((core^k).coeff j:ℚ)/
      ((70:ℚ)^(2*k+1+(2*k+1-l-j))*(840:ℚ)^(l-1)))*
      (Nat.choose (2*k+(2*k+1-l-j)) (2*k+1-l-j):ℚ) := by
    field_simp
  _=(((scaledCore^k).coeff j:ℚ)*(12:ℚ)^(2*k+1-l-j))*
     (Nat.choose (2*k+(2*k+1-l-j)) (2*k+1-l-j):ℚ) := by rw [ht]
  _=_ := by push_cast;ring

theorem pole_coefficient_has_integer_normalization (k l : ℕ)
 (hl1 : 1≤l) (hl : l≤2*k+1) :
 ∃ z : ℤ, (70*(2:ℚ)^k)*poleCoefficient k l/(840:ℚ)^(l-1)=(z:ℚ) :=
 ⟨poleInteger k l,normalized_pole_coefficient k l hl1 hl⟩

theorem pole_coefficient_one_integer (k : ℕ) :
 ∃ z : ℤ, (70*(2:ℚ)^k)*poleCoefficient k 1=(z:ℚ) := by
 have h := pole_coefficient_has_integer_normalization k 1 (by omega) (by omega)
 simpa using h

end RhinEnhancement.CoefficientClearing
