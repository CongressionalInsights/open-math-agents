import Mathlib

namespace DiffuseCubicOrders

open MeasureTheory

/-- The line determined by s and t on the cubic has third parameter -(s+t). -/
theorem secant_factorization (s t x : ℝ) :
    x^3 - (s^2+s*t+t^2)*x + s*t*(s+t) =
      (x-s)*(x-t)*(x+(s+t)) := by ring

/-- The derivative matrix of the slope and intercept has a Vandermonde determinant. -/
theorem secant_jacobian (s t : ℝ) :
    (2*s+t)*(-(s+2*t)*s) - (s+2*t)*(-(2*s+t)*t) =
      (2*s+t)*(s+2*t)*(t-s) := by ring

theorem secant_jacobian_ne_zero (s t : ℝ) (hst : s ≠ t)
    (hs : s ≠ -(s+t)) (ht : t ≠ -(s+t)) :
    (2*s+t)*(-(s+2*t)*s) - (s+2*t)*(-(2*s+t)*t) ≠ 0 := by
  rw [secant_jacobian]
  apply mul_ne_zero
  · apply mul_ne_zero
    · intro h
      exact hs (by linarith)
    · intro h
      exact ht (by linarith)
  · exact sub_ne_zero.mpr hst.symm

/-- Mapping each marginal separately preserves domination by their product.
This applies to the two continuous marginal distribution functions in the proof. -/
theorem rank_map_absolutelyContinuous {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (joint : Measure (α × β)) (left : Measure α) (right : Measure β)
    [SFinite left] [SFinite right] (h : joint ≪ left.prod right)
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    joint.map (Prod.map f g) ≪ (left.map f).prod (right.map g) := by
  rw [Measure.map_prod_map left right hf hg]
  exact h.map (hf.prodMap hg)

end DiffuseCubicOrders
