import ActualCore
import ClearedGrowth

namespace EffectiveCauchy.DerivativeBridge
open scoped Polynomial BigOperators

noncomputable def pole (m : ℕ) (z : ℂ) : ℂ := (70-z)^(-((m+1:ℕ):ℤ))

theorem pole_eq_div (m : ℕ) (z : ℂ) : pole m z=1/(70-z)^(m+1) := by
  simp only [pole,zpow_neg,zpow_natCast,one_div]

theorem iterated_poly_eval (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z)=fun z => (Polynomial.derivative^[n] P).eval z := by
  induction n with
  | zero => simp only [iteratedDeriv_zero,Function.iterate_zero,id_eq]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    simpa only [Function.iterate_succ_apply'] using
      (Polynomial.derivative^[n] P).deriv (x:=z)

theorem iterated_poly_zero (P : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => P.eval z) 0=(n.factorial:ℂ)*P.coeff n := by
  rw [iterated_poly_eval]
  change (Polynomial.derivative^[n] P).eval 0=(n.factorial:ℂ)*P.coeff n
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative]
  simp only [Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul]

theorem pole_derivative_zero (m d : ℕ) :
    iteratedDeriv d (pole m) 0=
      (d.factorial:ℂ)*((m+d).choose d:ℂ)/(70:ℂ)^(m+1+d) := by
  have hprod : (∏ i∈Finset.range d, ((-((m+1:ℕ):ℤ):ℂ)-(i:ℂ)))=
      (-1:ℂ)^d*((m+1).ascFactorial d:ℂ) := by
    calc
      _=∏ i∈Finset.range d, ((-1:ℂ)*((m+1+i:ℕ):ℂ)) := by
        apply Finset.prod_congr rfl
        intro i hi
        push_cast
        ring
      _=(-1:ℂ)^d*((m+1).ascFactorial d:ℂ) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const,Finset.card_range]
        congr 1
        rw [Nat.ascFactorial_eq_prod_range]
        push_cast
        rfl
  have hsign : (-1:ℂ)^d*(∏ i∈Finset.range d, ((-((m+1:ℕ):ℤ):ℂ)-(i:ℂ)))=
      ((m+1).ascFactorial d:ℂ) := by
    rw [hprod,←mul_assoc,←mul_pow]
    norm_num
  have hz : iteratedDeriv d (fun y : ℂ => y^(-((m+1:ℕ):ℤ))) 70=
      (∏ i∈Finset.range d, ((-((m+1:ℕ):ℤ):ℂ)-(i:ℂ)))*(70:ℂ)^(-((m+1:ℕ):ℤ)-d) := by
    rw [iteratedDeriv_eq_iterate]
    simpa only [Int.cast_neg] using iter_deriv_zpow (𝕜:=ℂ) (-((m+1:ℕ):ℤ)) (70:ℂ) d
  have h := congrFun (iteratedDeriv_comp_const_sub
    (n:=d) (f:=fun y : ℂ => y^(-((m+1:ℕ):ℤ))) (s:=(70:ℂ))) (0:ℂ)
  simp only [smul_eq_mul,sub_zero] at h
  change iteratedDeriv d (pole m) 0=(-1:ℂ)^d*
    iteratedDeriv d (fun y : ℂ => y^(-((m+1:ℕ):ℤ))) 70 at h
  rw [hz,←mul_assoc,hsign] at h
  rw [h,Nat.ascFactorial_eq_factorial_mul_choose]
  have he : -((m+1:ℕ):ℤ)-(d:ℤ)=-((m+1+d:ℕ):ℤ) := by omega
  rw [he,zpow_neg,zpow_natCast]
  push_cast
  ring

theorem polynomial_quotient_taylor (P : ℂ[X]) (m n : ℕ) :
    iteratedDeriv n (fun z => P.eval z/(70-z)^(m+1)) 0/(n.factorial:ℂ)=
      ∑ j∈Finset.range (n+1), P.coeff j*((m+(n-j)).choose (n-j):ℂ)/
        (70:ℂ)^(m+1+(n-j)) := by
  have he : (fun z : ℂ => P.eval z/(70-z)^(m+1))=
      fun z => P.eval z*pole m z := by
    funext z
    rw [pole_eq_div]
    ring
  have hf : ContDiffAt ℂ n (fun z => P.eval z) 0 := by
    simpa only [Polynomial.coe_aeval_eq_eval] using (P.contDiff_aeval (𝕜:=ℂ) n).contDiffAt
  have hg : ContDiffAt ℂ n (pole m) 0 := by
    change ContDiffAt ℂ n (fun z => pole m z) 0
    simp_rw [pole_eq_div]
    fun_prop (disch := norm_num)
  rw [he,iteratedDeriv_fun_mul hf hg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j≤ n := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
  rw [iterated_poly_zero,pole_derivative_zero]
  have hfac : (n.choose j:ℂ)*(j.factorial:ℂ)*((n-j).factorial:ℂ)=(n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hn0 : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  calc
    _=(P.coeff j*((m+(n-j)).choose (n-j):ℂ)/(70:ℂ)^(m+1+(n-j)))*
        ((n.choose j:ℂ)*(j.factorial:ℂ)*((n-j).factorial:ℂ)/(n.factorial:ℂ)) := by ring
    _=_ := by rw [hfac];simp only [div_self hn0,mul_one]

end EffectiveCauchy.DerivativeBridge

