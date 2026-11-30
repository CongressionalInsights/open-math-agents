import Mathlib

namespace ConicRootEnergy

/-- The two finite roots of a conic secant through a fixed point. -/
theorem chord_equation (x y a b : ℝ) :
    y = (a+b)*x-a*b ↔ (x-a)*b = y-x*a := by
  constructor <;> intro h <;> linarith only [h]

/-- In homogeneous coordinates the conic involution squares to a scalar. -/
theorem involution_square (x y z s t : ℝ) :
    (x*(x*s-y*t)-y*(z*s-x*t), z*(x*s-y*t)-x*(z*s-x*t)) =
    ((x^2-y*z)*s, (x^2-y*z)*t) := by
  ext <;> ring

/-- On trace-zero matrices, the trace pairing with g vanishes everywhere
only for scalar g. Otherwise its zero locus in center coordinates is a line. -/
theorem trace_hyperplane (a b c d : ℝ) :
    (∀ x y z : ℝ, (a-d)*x-c*y+b*z = 0) ↔ a = d ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h₁ := h 1 0 0
    have h₂ := h 0 0 1
    have h₃ := h 0 1 0
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    intro x y z
    ring

end ConicRootEnergy
