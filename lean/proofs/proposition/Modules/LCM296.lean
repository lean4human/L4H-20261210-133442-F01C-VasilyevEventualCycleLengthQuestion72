import LCMThree

namespace EffectiveLCM.Rational296
open EffectiveLCM

def lhs (n : ℕ) : ℕ := 1806^n*25^totalParts n
def rhs (n : ℕ) : ℕ := 74^totalParts n*sylvesterWeight n
def scalarValid (n : ℕ) : Bool := decide (lhs n≤ rhs n)

theorem literal_scalar_base :
    (List.range 1806).all (fun r => scalarValid (7896+r))=true := by decide +kernel

theorem literal_scalar_block : lhs 1806≤ rhs 1806 := by decide +kernel

theorem literal_last_failure : ¬lhs 7895≤ rhs 7895 := by decide +kernel

theorem totalParts_period (n : ℕ) : totalParts (n+1806)=totalParts n+1805 := by
  unfold totalParts sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  omega

theorem weight_period (n : ℕ) :
    sylvesterWeight (n+1806)=sylvesterWeight n*sylvesterWeight 1806 := by
  have h2 : (n+1806)/2=n/2+1806/2 := by omega
  have h3 : (n+1806)/3=n/3+1806/3 := by omega
  have h7 : (n+1806)/7=n/7+1806/7 := by omega
  have h43 : (n+1806)/43=n/43+1806/43 := by omega
  unfold sylvesterWeight sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  rw [h2,h3,h7,h43]
  generalize 1806/2 = a
  generalize 1806/3 = b
  generalize 1806/7 = c
  generalize 1806/43 = d
  simp only [pow_add]
  ac_rfl

theorem totalParts_1806 : totalParts 1806=1805 := by
  unfold totalParts sylvesterPart2 sylvesterPart3 sylvesterPart7 sylvesterPart43
  omega

theorem lhs_period (n : ℕ) : lhs (n+1806)=lhs n*lhs 1806 := by
  unfold lhs
  rw [totalParts_period,totalParts_1806,pow_add,pow_add]
  exact Nat.mul_mul_mul_comm _ _ _ _

theorem rhs_period (n : ℕ) : rhs (n+1806)=rhs n*rhs 1806 := by
  unfold rhs
  rw [totalParts_period,weight_period,totalParts_1806,pow_add]
  exact Nat.mul_mul_mul_comm _ _ _ _

theorem scalar_period_step (n : ℕ) (hn : lhs n≤ rhs n) : lhs (n+1806)≤ rhs (n+1806) := by
  rw [lhs_period,rhs_period]
  exact Nat.mul_le_mul hn literal_scalar_block

theorem scalar_good (n : ℕ) (hn : 7896≤ n) : lhs n≤ rhs n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n<9702
    · have hi : n-7896∈List.range 1806 := List.mem_range.mpr (by omega)
      have hc := List.all_eq_true.mp literal_scalar_base (n-7896) hi
      have hg : lhs (7896+(n-7896))≤ rhs (7896+(n-7896)) := of_decide_eq_true hc
      simpa only [Nat.add_sub_of_le hn] using hg
    · have hp := ih (n-1806) (by omega) (by omega : 7896≤ n-1806)
      have hs := scalar_period_step (n-1806) hp
      simpa only [Nat.sub_add_cancel (by omega : 1806≤ n)] using hs

theorem multinomial_rational_contraction (n : ℕ) (hn : 7896≤ n) :
    sylvesterMultinomial n*25^totalParts n≤74^totalParts n := by
  have hw : sylvesterMultinomial n*sylvesterWeight n≤1806^n := by
    simpa only [sylvesterWeight,mul_assoc] using sylvesterMultinomial_weighted_le n
  have hf := scalar_good n hn
  have hpos : 0< sylvesterWeight n := by unfold sylvesterWeight;positivity
  have hmul : (sylvesterMultinomial n*25^totalParts n)*sylvesterWeight n≤
      74^totalParts n*sylvesterWeight n := by
    calc
      _=(sylvesterMultinomial n*sylvesterWeight n)*25^totalParts n := by ac_rfl
      _≤1806^n*25^totalParts n := Nat.mul_le_mul_right _ hw
      _≤_ := hf
  exact (mul_le_mul_iff_left₀ hpos).mp hmul

def prefixCheck : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0,_,_,_,_ => true
 | steps+1,k,L,T,U => decide (L*U≤ T) &&
    prefixCheck steps (k+1) (Nat.lcm L (k+1)) (74*T) (25*U)

theorem literal_lcm_prefix : prefixCheck 7896 0 1 1 1=true := by decide +kernel

theorem prefixCheck_sound (steps k : ℕ)
    (hc : prefixCheck steps k (rangeLCM k) (74^k) (25^k)=true) :
    ∀ i, i< steps → rangeLCM (k+i)*25^(k+i)≤74^(k+i) := by
  induction steps generalizing k with
  | zero => intro i hi;omega
  | succ steps ih =>
    simp only [prefixCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨h0,htail⟩
    have hnext : prefixCheck steps (k+1) (rangeLCM (k+1)) (74^(k+1)) (25^(k+1))=true := by
      rw [rangeLCM_succ,pow_succ,pow_succ]
      simpa only [Nat.mul_comm] using htail
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero] using h0
    | succ i =>
      have h := ih (k+1) hnext i (by omega)
      have he : k+1+i=k+(i+1) := by omega
      simpa only [he,Nat.succ_eq_add_one] using h

theorem rangeLCM_prefix (n : ℕ) (hn : n<7896) : rangeLCM n*25^n≤74^n := by
  have hc : prefixCheck 7896 0 (rangeLCM 0) (74^0) (25^0)=true := by
    simpa only [rangeLCM_zero,pow_zero] using literal_lcm_prefix
  simpa only [Nat.zero_add] using prefixCheck_sound 7896 0 hc n hn

theorem rangeLCM_le_rational_pow (n : ℕ) : rangeLCM n*25^n≤74^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n<7896
    · exact rangeLCM_prefix n hsmall
    · have hn : 7896≤ n := by omega
      have hr : sylvesterRemainder n< n := sylvesterRemainder_lt n (by omega)
      have hind := ih (sylvesterRemainder n) hr
      have hparts : totalParts n+sylvesterRemainder n=n := by
        simpa only [totalParts] using sylvester_parts_add_remainder n
      calc
        rangeLCM n*25^n≤(sylvesterMultinomial n*rangeLCM (sylvesterRemainder n))*25^n :=
          Nat.mul_le_mul_right _ (rangeLCM_le_sylvesterMultinomial_mul_rangeLCM n)
        _=(sylvesterMultinomial n*25^totalParts n)*
            (rangeLCM (sylvesterRemainder n)*25^sylvesterRemainder n) := by
          have he : 25^n=25^totalParts n*25^sylvesterRemainder n := by
            rw [←pow_add,hparts]
          rw [he]
          ac_rfl
        _≤74^totalParts n*74^sylvesterRemainder n :=
          Nat.mul_le_mul (multinomial_rational_contraction n hn) hind
        _=74^n := by rw [←pow_add,hparts]

theorem rangeLCM_le_real_pow (n : ℕ) : (rangeLCM n:ℝ)≤((74:ℝ)/25)^n := by
  have h : (rangeLCM n:ℝ)*(25:ℝ)^n≤(74:ℝ)^n := by
    exact_mod_cast rangeLCM_le_rational_pow n
  rw [div_pow]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<(25:ℝ)^n)).mpr h


def cap (n : ℕ) : ℕ := 74^n/25^n

def regularizedDenominator (n : ℕ) : ℕ := rangeLCM n*(cap n/rangeLCM n)

theorem rangeLCM_le_cap (n : ℕ) : rangeLCM n≤ cap n :=
  (Nat.le_div_iff_mul_le (by positivity : 0<(25:ℕ)^n)).mpr (rangeLCM_le_rational_pow n)

theorem quotient_multiple (D M : ℕ) (hD : 0< D) (hDM : D≤ M) :
    D*(M/D)≤ M ∧ M<2*(D*(M/D)) ∧ D∣D*(M/D) := by
  have hquot := Nat.div_pos hDM hD
  have hDle : D≤ D*(M/D) := by
    calc
      D=D*1 := by omega
      _≤ D*(M/D) := Nat.mul_le_mul_left D (by omega)
  have hmod := Nat.mod_lt M hD
  have heq := Nat.mod_add_div M D
  exact ⟨Nat.mul_div_le M D,by omega,⟨M/D,rfl⟩⟩

theorem regularized_nat_bounds (n : ℕ) :
    regularizedDenominator n*25^n≤74^n ∧
      74^n<4*regularizedDenominator n*25^n ∧ rangeLCM n∣regularizedDenominator n := by
  have hD := rangeLCM_pos n
  have hDM := rangeLCM_le_cap n
  rcases quotient_multiple (rangeLCM n) (cap n) hD hDM with ⟨hu,hl,hdvd⟩
  change regularizedDenominator n≤ cap n at hu
  change cap n<2*regularizedDenominator n at hl
  change rangeLCM n∣regularizedDenominator n at hdvd
  have hMpos : 0< cap n := lt_of_lt_of_le hD hDM
  have hB : 0<(25:ℕ)^n := by positivity
  have hfloor : 74^n<25^n*(cap n+1) := Nat.lt_mul_div_succ _ hB
  have hMup : cap n*25^n≤74^n := Nat.div_mul_le_self _ _
  refine ⟨(Nat.mul_le_mul_right _ hu).trans hMup,?_,hdvd⟩
  calc
    74^n<25^n*(cap n+1) := hfloor
    _≤25^n*(2*cap n) := Nat.mul_le_mul_left _ (by omega)
    _<25^n*(4*regularizedDenominator n) := Nat.mul_lt_mul_of_pos_left (by omega) hB
    _=4*regularizedDenominator n*25^n := by ac_rfl

theorem regularized_pos (n : ℕ) : 0< regularizedDenominator n := by
  have h := (regularized_nat_bounds n).2.1
  by_contra hn
  have hz : regularizedDenominator n=0 := by omega
  simp only [hz,mul_zero,zero_mul,Nat.not_lt_zero] at h

theorem regularized_real_bounds (n : ℕ) :
    (regularizedDenominator n:ℝ)≤((74:ℝ)/25)^n ∧
      ((74:ℝ)/25)^n<4*(regularizedDenominator n:ℝ) := by
  have h := regularized_nat_bounds n
  constructor
  · rw [div_pow]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<(25:ℝ)^n)).mpr
    exact_mod_cast h.1
  · rw [div_pow]
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<(25:ℝ)^n)).mpr
    exact_mod_cast h.2.1

theorem denominator_dvd_regularized {n d : ℕ} (hd : 1≤ d) (hdn : d≤ n) :
    d∣regularizedDenominator n :=
  (denominator_dvd_rangeLCM hd hdn).trans (regularized_nat_bounds n).2.2

/-- A barrier for this four-floor scalar criterion, not for the true LCM. -/
theorem literal_method_barrier295 :
    59^1805*sylvesterWeight 1806<1806^1806*20^1805 := by decide +kernel

end EffectiveLCM.Rational296



