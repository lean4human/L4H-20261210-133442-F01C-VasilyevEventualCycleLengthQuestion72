import Mathlib
import MomentRatios

/-! Positive-measure moment log-convexity from nonnegative quadratic
integrals. The moment integrability/positivity hypotheses are explicit. -/
open MeasureTheory

namespace IntegralMoments

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem moment_logconvex (f : α → ℝ) (k : ℕ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (h0 : Integrable (fun x => f x^k) μ)
    (h1 : Integrable (fun x => f x^(k+1)) μ)
    (h2 : Integrable (fun x => f x^(k+2)) μ)
    (hp : 0 < ∫ x, f x^k ∂μ) :
    (∫ x, f x^(k+1) ∂μ)^2 ≤
      (∫ x, f x^k ∂μ) * (∫ x, f x^(k+2) ∂μ) := by
  let A := ∫ x, f x^k ∂μ
  let B := ∫ x, f x^(k+1) ∂μ
  let C := ∫ x, f x^(k+2) ∂μ
  let t := B/A
  have hnonnegative : ∀ᵐ x ∂μ,
      0 ≤ f x^(k+2)-(2*t)*(f x^(k+1))+t^2*f x^k := by
    filter_upwards [hf] with x hx
    have hq : 0 ≤ f x^k*(f x-t)^2 :=
      mul_nonneg (pow_nonneg hx k) (sq_nonneg _)
    have heq : f x^(k+2)-(2*t)*(f x^(k+1))+t^2*f x^k =
        f x^k*(f x-t)^2 := by
      simp only [pow_add,pow_one,pow_two]
      ring
    rw [heq]
    exact hq
  have hint := MeasureTheory.integral_nonneg_of_ae hnonnegative
  have hsplit : (∫ x, f x^(k+2)-(2*t)*(f x^(k+1))+t^2*f x^k ∂μ) =
      (∫ x, f x^(k+2)-(2*t)*(f x^(k+1)) ∂μ) +
        (∫ x, t^2*f x^k ∂μ) :=
    MeasureTheory.integral_add (h2.sub (h1.const_mul (2*t))) (h0.const_mul (t^2))
  have hsub : (∫ x, f x^(k+2)-(2*t)*(f x^(k+1)) ∂μ) =
      (∫ x, f x^(k+2) ∂μ)-(∫ x, (2*t)*(f x^(k+1)) ∂μ) :=
    MeasureTheory.integral_sub h2 (h1.const_mul (2*t))
  rw [hsplit,hsub,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hint
  change 0 ≤ C-(2*t)*B+t^2*A at hint
  have hA : 0 < A := hp
  have hpos := mul_nonneg (le_of_lt hA) hint
  have hidentity : A*(C-(2*t)*B+t^2*A)=A*C-B^2 := by
    dsimp [t]
    field_simp [ne_of_gt hA]
    ring
  rw [hidentity] at hpos
  change B^2 ≤ A*C
  linarith

theorem all_moments_logconvex (f : α → ℝ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : ∀ k : ℕ, Integrable (fun x => f x^k) μ)
    (hp : ∀ k : ℕ, 0 < ∫ x, f x^k ∂μ) :
    ∀ k : ℕ, (∫ x, f x^(k+1) ∂μ)^2 ≤
      (∫ x, f x^k ∂μ) * (∫ x, f x^(k+2) ∂μ) := by
  intro k
  exact moment_logconvex f k hf (hi k) (hi (k+1)) (hi (k+2)) (hp k)



theorem weighted_moment_logconvex (f w : α → ℝ) (k : ℕ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (h0 : Integrable (fun x => f x^k*w x) μ)
    (h1 : Integrable (fun x => f x^(k+1)*w x) μ)
    (h2 : Integrable (fun x => f x^(k+2)*w x) μ)
    (hp : 0 < ∫ x, f x^k*w x ∂μ) :
    (∫ x, f x^(k+1)*w x ∂μ)^2 ≤
      (∫ x, f x^k*w x ∂μ) * (∫ x, f x^(k+2)*w x ∂μ) := by
  let A := ∫ x, f x^k*w x ∂μ
  let B := ∫ x, f x^(k+1)*w x ∂μ
  let C := ∫ x, f x^(k+2)*w x ∂μ
  let t := B/A
  have hnonnegative : ∀ᵐ x ∂μ,
      0 ≤ f x^(k+2)*w x-(2*t)*(f x^(k+1)*w x)+t^2*(f x^k*w x) := by
    filter_upwards [hf,hw] with x hx hxw
    have hq : 0 ≤ (f x^k*w x)*(f x-t)^2 :=
      mul_nonneg (mul_nonneg (pow_nonneg hx k) hxw) (sq_nonneg _)
    have heq : f x^(k+2)*w x-(2*t)*(f x^(k+1)*w x)+t^2*(f x^k*w x) =
        (f x^k*w x)*(f x-t)^2 := by
      simp only [pow_add,pow_one,pow_two]
      ring
    rw [heq]
    exact hq
  have hint := MeasureTheory.integral_nonneg_of_ae hnonnegative
  have hsplit : (∫ x, f x^(k+2)*w x-(2*t)*(f x^(k+1)*w x)+t^2*(f x^k*w x) ∂μ) =
      (∫ x, f x^(k+2)*w x-(2*t)*(f x^(k+1)*w x) ∂μ) +
        (∫ x, t^2*(f x^k*w x) ∂μ) :=
    MeasureTheory.integral_add (h2.sub (h1.const_mul (2*t))) (h0.const_mul (t^2))
  have hsub : (∫ x, f x^(k+2)*w x-(2*t)*(f x^(k+1)*w x) ∂μ) =
      (∫ x, f x^(k+2)*w x ∂μ)-(∫ x, (2*t)*(f x^(k+1)*w x) ∂μ) :=
    MeasureTheory.integral_sub h2 (h1.const_mul (2*t))
  rw [hsplit,hsub,MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hint
  change 0 ≤ C-(2*t)*B+t^2*A at hint
  have hA : 0 < A := hp
  have hpos := mul_nonneg (le_of_lt hA) hint
  have hidentity : A*(C-(2*t)*B+t^2*A)=A*C-B^2 := by
    dsimp [t]
    field_simp [ne_of_gt hA]
    ring
  rw [hidentity] at hpos
  change B^2 ≤ A*C
  linarith

theorem all_weighted_moments_logconvex (f w : α → ℝ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hi : ∀ k : ℕ, Integrable (fun x => f x^k*w x) μ)
    (hp : ∀ k : ℕ, 0 < ∫ x, f x^k*w x ∂μ) :
    ∀ k : ℕ, (∫ x, f x^(k+1)*w x ∂μ)^2 ≤
      (∫ x, f x^k*w x ∂μ) * (∫ x, f x^(k+2)*w x ∂μ) := by
  intro k
  exact weighted_moment_logconvex f w k hf hw (hi k) (hi (k+1)) (hi (k+2)) (hp k)

theorem weighted_moments_two_step_lower (f w : α → ℝ)
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hi : ∀ k : ℕ, Integrable (fun x => f x^k*w x) μ)
    (hp : ∀ k : ℕ, 0 < ∫ x, f x^k*w x ∂μ)
    (c : ℝ)
    (hseed : c*(∫ x, f x^0*w x ∂μ) < ∫ x, f x^2*w x ∂μ) (k : ℕ) :
    c*(∫ x, f x^k*w x ∂μ) < ∫ x, f x^(k+2)*w x ∂μ := by
  exact MomentRatios.uniform_two_step_lower
    (fun j => ∫ x, f x^j*w x ∂μ) hp
    (all_weighted_moments_logconvex f w hf hw hi hp) c hseed k

end IntegralMoments
