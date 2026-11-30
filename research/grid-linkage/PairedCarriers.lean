import Mathlib

namespace PairedCarriers

/-- Each of four distinct straight directions is a root of the binary
curvature cubic in the finite slope chart. -/
theorem four_directions_force_zero (p : Polynomial ℝ) (s : Finset ℝ)
    (hd : p.natDegree ≤ 3) (hs : 4 ≤ s.card)
    (h : ∀ x ∈ s, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : s.val ⊆ p.roots := by
    intro x hx
    exact (Polynomial.mem_roots hp).2 (h x hx)
  have := Polynomial.card_le_degree_of_subset_roots hsub
  omega

/-- Squaring a root of the line section of the nodal cubic sends it
onto the chord with the displayed new slope and intercept. -/
theorem nodal_squared_chord (t m b : ℝ) (h : t^3-m*t^2-b*t-1=0) :
    (t^2)^3 - (m^2+2*b)*(t^2)^2 - (2*m-b^2)*t^2 - 1 = 0 := by
  linear_combination (t^3+m*t^2-b*t+1)*h

/-- The curvature determinant of that quadratic map has exactly the
nodal cubic section as its polynomial in the marked direction. -/
theorem nodal_bending (m b u : ℝ) :
    (2*m-2*u)*(-2*u^2)-(2+2*b*u)*2 = 4*(u^3-m*u^2-b*u-1) := by ring

/-- The worst residual assignment cost in the refined selector count
occurs when only one hit remains outside the invariant curve. -/
theorem residual_assignment_bound (g s m cost : ℕ) (hs : 0 < s)
    (h : g*s*m ≤ (g+2*s+1)*cost) : g*m ≤ (g+3)*cost := by
  have h1 : g+1 ≤ (g+1)*s := by
    simpa using Nat.mul_le_mul_left (g+1) (show 1 ≤ s by omega)
  have h2 : g+2*s+1 ≤ (g+3)*s := by nlinarith only [h1]
  have h3 := h.trans (Nat.mul_le_mul_right cost h2)
  by_contra! h4
  have h5 := Nat.mul_lt_mul_of_pos_right h4 hs
  nlinarith only [h3,h5]

end PairedCarriers
