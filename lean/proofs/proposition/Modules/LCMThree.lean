import LCMRecurrence
import Mathlib

namespace EffectiveLCM

def weightF (n : ℕ) : ℕ :=
  2709^(n/2)*1806^(n/3)*774^(n/7)*126^(n/43)
def scalarValid (n : ℕ) : Bool := decide (1806^n≤ weightF n)

theorem literal_scalar_base :
    (List.range 1806).all (fun r => scalarValid (1050+r))=true := by decide +kernel

theorem literal_scalar_block : 1806^1806≤ weightF 1806 := by decide +kernel

theorem literal_last_failure : ¬1806^1049≤ weightF 1049 := by decide +kernel

theorem weightF_period (n : ℕ) : weightF (n+1806)=weightF n*weightF 1806 := by
  have h2 : (n+1806)/2=n/2+1806/2 := by omega
  have h3 : (n+1806)/3=n/3+1806/3 := by omega
  have h7 : (n+1806)/7=n/7+1806/7 := by omega
  have h43 : (n+1806)/43=n/43+1806/43 := by omega
  unfold weightF
  rw [h2,h3,h7,h43]
  generalize 1806/2 = a
  generalize 1806/3 = b
  generalize 1806/7 = c
  generalize 1806/43 = d
  simp only [pow_add]
  ac_rfl

theorem scalar_period_step (n : ℕ) (hn : 1806^n≤ weightF n) :
    1806^(n+1806)≤ weightF (n+1806) := by
  rw [weightF_period,pow_add]
  exact Nat.mul_le_mul hn literal_scalar_block

theorem scalar_good (n : ℕ) (hn : 1050≤ n) : 1806^n≤ weightF n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n<2856
    · have hi : n-1050∈List.range 1806 := List.mem_range.mpr (by omega)
      have hc := List.all_eq_true.mp literal_scalar_base (n-1050) hi
      have hgood : 1806^(1050+(n-1050))≤ weightF (1050+(n-1050)) :=
        of_decide_eq_true hc
      simpa only [Nat.add_sub_of_le hn] using hgood
    · have hprev : 1050≤ n-1806 := by omega
      have hlt : n-1806< n := by omega
      have hp := ih (n-1806) hlt hprev
      have hs := scalar_period_step (n-1806) hp
      simpa only [Nat.sub_add_cancel (by omega : 1806≤ n)] using hs

def totalParts (n : ℕ) : ℕ :=
  sylvesterPart2 n+sylvesterPart3 n+sylvesterPart7 n+sylvesterPart43 n

def sylvesterWeight (n : ℕ) : ℕ :=
  903^sylvesterPart2 n*602^sylvesterPart3 n*258^sylvesterPart7 n*42^sylvesterPart43 n

theorem weightF_identity (n : ℕ) : weightF n=3^totalParts n*sylvesterWeight n := by
  unfold weightF totalParts sylvesterWeight sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  rw [show(2709:ℕ)=3*903 by decide,show(1806:ℕ)=3*602 by decide,
    show(774:ℕ)=3*258 by decide,show(126:ℕ)=3*42 by decide]
  simp only [mul_pow,pow_add]
  ac_rfl

theorem multinomial_three_contraction (n : ℕ) (hn : 1050≤ n) :
    sylvesterMultinomial n*3^sylvesterRemainder n≤3^n := by
  have hw : sylvesterMultinomial n*sylvesterWeight n≤1806^n := by
    simpa only [sylvesterWeight,mul_assoc] using sylvesterMultinomial_weighted_le n
  have hf := scalar_good n hn
  rw [weightF_identity] at hf
  have hpos : 0< sylvesterWeight n := by unfold sylvesterWeight;positivity
  have hm : sylvesterMultinomial n≤3^totalParts n :=
    (mul_le_mul_iff_left₀ hpos).mp (hw.trans hf)
  have hparts : totalParts n+sylvesterRemainder n=n := by
    simpa only [totalParts] using sylvester_parts_add_remainder n
  calc
    _≤3^totalParts n*3^sylvesterRemainder n := Nat.mul_le_mul_right _ hm
    _=3^(totalParts n+sylvesterRemainder n) := (pow_add _ _ _).symm
    _=3^n := by rw [hparts]

theorem rangeLCM_zero : rangeLCM 0=1 := by decide

theorem rangeLCM_succ (n : ℕ) : rangeLCM (n+1)=Nat.lcm (rangeLCM n) (n+1) := by
  have hset : Finset.Icc 1 (n+1)=insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  unfold rangeLCM
  rw [hset,Finset.lcm_insert]
  exact Nat.lcm_comm _ _

def prefixCheck : ℕ → ℕ → ℕ → ℕ → Bool
 | 0,_,_,_ => true
 | steps+1,k,L,T => decide (L≤ T) && prefixCheck steps (k+1) (Nat.lcm L (k+1)) (3*T)

theorem literal_lcm_prefix : prefixCheck 1050 0 1 1=true := by decide +kernel

theorem prefixCheck_sound (steps k : ℕ)
    (hc : prefixCheck steps k (rangeLCM k) (3^k)=true) :
    ∀ i, i< steps → rangeLCM (k+i)≤3^(k+i) := by
  induction steps generalizing k with
  | zero => intro i hi;omega
  | succ steps ih =>
    simp only [prefixCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨h0,htail⟩
    have hnext : prefixCheck steps (k+1) (rangeLCM (k+1)) (3^(k+1))=true := by
      rw [rangeLCM_succ,pow_succ]
      simpa only [Nat.mul_comm] using htail
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero] using h0
    | succ i =>
      have h := ih (k+1) hnext i (by omega)
      convert h using 1 <;> congr 1 <;> omega

theorem rangeLCM_prefix (n : ℕ) (hn : n<1050) : rangeLCM n≤3^n := by
  have hc : prefixCheck 1050 0 (rangeLCM 0) (3^0)=true := by
    simpa only [rangeLCM_zero,pow_zero] using literal_lcm_prefix
  simpa only [Nat.zero_add] using prefixCheck_sound 1050 0 hc n hn

theorem sylvesterRemainder_lt (n : ℕ) (hn : 1050≤ n) : sylvesterRemainder n< n := by
  have hsum := sylvester_parts_sum_le n
  have hpart : 0< sylvesterPart2 n := by unfold sylvesterPart2;omega
  unfold sylvesterRemainder
  omega

theorem rangeLCM_le_three_pow (n : ℕ) : rangeLCM n≤3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n<1050
    · exact rangeLCM_prefix n hsmall
    · have hn : 1050≤ n := by omega
      have hind := ih (sylvesterRemainder n) (sylvesterRemainder_lt n hn)
      calc
        rangeLCM n≤ sylvesterMultinomial n*rangeLCM (sylvesterRemainder n) :=
          rangeLCM_le_sylvesterMultinomial_mul_rangeLCM n
        _≤ sylvesterMultinomial n*3^sylvesterRemainder n := Nat.mul_le_mul_left _ hind
        _≤3^n := multinomial_three_contraction n hn


/-- A divisible denominator with deterministic base-three growth. -/
def regularizedDenominator (n : ℕ) : ℕ := rangeLCM n*(3^n/rangeLCM n)

theorem regularizedDenominator_bounds (n : ℕ) :
    regularizedDenominator n≤3^n ∧ 3^n<2*regularizedDenominator n ∧
      rangeLCM n∣regularizedDenominator n := by
  have hD := rangeLCM_pos n
  have hDM := rangeLCM_le_three_pow n
  have hquot := Nat.div_pos hDM hD
  have hDle : rangeLCM n≤rangeLCM n*(3^n/rangeLCM n) := by
    calc
      rangeLCM n=rangeLCM n*1 := by omega
      _≤rangeLCM n*(3^n/rangeLCM n) := Nat.mul_le_mul_left _ (by omega)
  have hmod := Nat.mod_lt (3^n) hD
  have heq := Nat.mod_add_div (3^n) (rangeLCM n)
  exact ⟨Nat.mul_div_le _ _,by unfold regularizedDenominator;omega,⟨_,rfl⟩⟩

theorem regularizedDenominator_pos (n : ℕ) : 0<regularizedDenominator n := by
  have h := (regularizedDenominator_bounds n).2.1
  have hp : 0<(3:ℕ)^n := by positivity
  omega

theorem denominator_dvd_regularized {n d : ℕ} (hd : 1≤d) (hdn : d≤n) :
    d∣regularizedDenominator n :=
  (denominator_dvd_rangeLCM hd hdn).trans (regularizedDenominator_bounds n).2.2

end EffectiveLCM


