import Mathlib

/-! Finite moment estimates for the pair-discrepancy argument.
Weights are real. In the variance estimate x,y,z already include the
three coefficients of the centered collinearity equation. -/
namespace OrchardRoots.PairBalance
open Finset Matrix

variable {I : Type*}

theorem projection_second_moment (s : Finset I) (w : I → ℝ) (u : I → Fin 3 → ℝ)
    (iso : ∀ i j, ∑ x ∈ s, w x * (u x i * u x j) = if i = j then (1:ℝ)/3 else 0)
    (v : Fin 3 → ℝ) (hv : v ⬝ᵥ v = 1) :
    ∑ x ∈ s, w x * (v ⬝ᵥ u x)^2 = (1:ℝ)/3 := by
  calc
    _ = ∑ x ∈ s, ∑ i : Fin 3, ∑ j : Fin 3,
          (v i * v j) * (w x * (u x i * u x j)) := by
      apply sum_congr rfl
      intro x _
      rw [dotProduct, pow_two, sum_mul_sum]
      simp_rw [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (v i * v j) * ∑ x ∈ s, w x * (u x i * u x j) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = (v ⬝ᵥ v) * (1/3) := by
      simp_rw [iso, mul_ite, mul_zero]
      simp [dotProduct,sum_mul]
    _ = _ := by rw [hv,one_mul]

theorem independently_drawn (s : Finset I) (w : I → ℝ) (u : I → Fin 3 → ℝ)
    (tot : ∑ x ∈ s, w x = 1)
    (norm : ∀ x ∈ s, u x ⬝ᵥ u x = 1)
    (iso : ∀ i j, ∑ x ∈ s, w x * (u x i * u x j) = if i = j then (1:ℝ)/3 else 0) :
    (∑ x ∈ s, w x * ∑ y ∈ s, w y * (u x ⬝ᵥ u y)^2) = (1:ℝ)/3 := by
  calc
    _ = ∑ x ∈ s, w x * (1/3) := by
      exact sum_congr rfl fun x hx => by
        rw [projection_second_moment s w u iso (u x) (norm x hx)]
    _ = _ := by rw [← sum_mul,tot,one_mul]

/-- The event T forces B or C. The more selective the tails B,C,
the less pair discrepancy is needed to exclude T. -/
theorem tail (t b c tb tc ε : ℝ)
    (ht : 0 ≤ t) (hb : b ≤ 1/10) (hc : c ≤ 1/10) (h : t ≤ tb+tc)
    (h1 : tb ≤ t*b+ε) (h2 : tc ≤ t*c+ε) :
    t ≤ (5/2)*ε := by
  nlinarith only [h,h1,h2,mul_le_mul_of_nonneg_left hb ht,mul_le_mul_of_nonneg_left hc ht]

/-- A near linear constraint and small pair covariances force small
variance, with no independence assumption on all three variables together. -/
theorem variance (s : Finset I) (w x y z : I → ℝ) (ε : ℝ)
    (p : -ε ≤ ∑ i ∈ s, w i * (x i * y i))
    (q : -ε ≤ ∑ i ∈ s, w i * (x i * z i))
    (r : -ε ≤ ∑ i ∈ s, w i * (y i * z i)) :
    (∑ i ∈ s, w i * ((x i)^2 + (y i)^2 + (z i)^2)) ≤
      (∑ i ∈ s, w i * (x i + y i + z i)^2) + 6*ε := by
  have h : (∑ i ∈ s, w i * (x i + y i + z i)^2) =
      (∑ i ∈ s, w i * ((x i)^2 + (y i)^2 + (z i)^2)) +
      2*(∑ i ∈ s, w i * (x i * y i)) + 2*(∑ i ∈ s, w i * (x i * z i)) +
      2*(∑ i ∈ s, w i * (y i * z i)) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [h,p,q,r]

/-- Subtracting an affine function and dividing by a common nonzero
scale retains the exact three-point condition. -/
theorem recenter (x y z u v w a b d : ℝ)
    (h : (y-z)*u+(z-x)*v+(x-y)*w = 0) :
    (y-z)*((u-a*x-b)/d) + (z-x)*((v-a*y-b)/d) + (x-y)*((w-a*z-b)/d) = 0 := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, ← add_div]
  have : (y-z)*(u-a*x-b)+(z-x)*(v-a*y-b)+(x-y)*(w-a*z-b) = 0 := by
    linear_combination h
  rw [this,zero_div]

#print axioms independently_drawn
#print axioms tail
#print axioms variance
#print axioms recenter
end OrchardRoots.PairBalance
