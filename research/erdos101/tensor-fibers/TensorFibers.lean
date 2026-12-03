import Mathlib

namespace TensorFibers

/-- A common nonzero parameter for the two mixed polar equations kills the pencil minor. -/
theorem pencil_minor (u v l m q r : ℝ) (h : u ≠ 0 ∨ v ≠ 0)
    (h₁ : u*l + v*m = 0) (h₂ : u*q + v*r = 0) : l*r - m*q = 0 := by
  rcases h with hu | hv
  · apply (mul_eq_zero.mp (_ : u*(l*r-m*q) = 0)).resolve_left hu
    linear_combination r*h₁ - m*h₂
  · apply (mul_eq_zero.mp (_ : v*(l*r-m*q) = 0)).resolve_left hv
    linear_combination l*h₂ - q*h₁

/-- The alternating binary cubic pairing on two powers transforms by the cube of the area. -/
theorem bracket_on_powers (u v r s : ℝ) :
    u^3*s^3 - 3*(u^2*v)*(r*s^2) + 3*(u*v^2)*(r^2*s) - v^3*r^3 =
      (u*s-v*r)^3 := by ring

/-- Evaluate the line invariant when the second binary form has the three specified roots. -/
theorem bracket_on_chord (l q u v : ℝ) :
    -3*l*(-u/3) + 3*q*(v/3) = u*l + v*q := by ring

/-- The nonzero polar of a certified pair transfers the vanishing to a second fiber. -/
theorem propagate_fiber (l q m r α β : ℝ) (h : l ≠ 0 ∨ q ≠ 0)
    (hdet : l*r-m*q = 0) (hfit : α*l+β*q = 0) : α*m+β*r = 0 := by
  rcases h with hl | hq
  · apply (mul_eq_zero.mp (_ : l*(α*m+β*r) = 0)).resolve_left hl
    linear_combination m*hfit + β*hdet
  · apply (mul_eq_zero.mp (_ : q*(α*m+β*r) = 0)).resolve_left hq
    linear_combination r*hfit - α*hdet

/-- Vieta eliminates the two conic endpoints from the marked triple equation. -/
theorem conic_selector (q₀ q₁ q₂ a₀ a₁ a₂ a₃ s u v : ℝ)
    (hs : q₂*(u+v) = -q₁) (hp : q₂*(u*v) = q₀) :
    q₂*(3*a₀+a₁*(s+u+v)+a₂*(s*u+s*v+u*v)+3*a₃*s*u*v) =
      (a₁*q₂-a₂*q₁+3*a₃*q₀)*s+(3*a₀*q₂-a₁*q₁+a₂*q₀) := by
  linear_combination (a₁+a₂*s)*hs+(a₂+3*a₃*s)*hp

/-- Concentration at a minimum-degree table forces a gap in the occupancy of a cubic. -/
theorem occupancy_gap (δ n r B : ℝ) (hr : 0 ≤ r) (hsmall : r ≤ δ*n)
    (count : δ*n*r ≤ r^2/2+B) : δ*n*r ≤ 2*B := by
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hsmall)]

/-- A true binary-cubic triple eliminates all mixed terms on its carrier. -/
theorem polar_on_line (A B l q u v : ℝ) (h : u*l+v*q = 0) :
    u^3*A + 3*u^2*v*l + 3*u*v^2*q + v^3*B = u^3*A+v^3*B := by
  linear_combination 3*u*v*h

/-- Off the diagonal there is no collinear choice of cube-root lifts, even over the complex numbers. -/
theorem cyclic_surface_obstruction {K : Type*} [Field K] [CharZero K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y ≠ 0) : (x+y)^3 ≠ x^3+y^3 := by
  intro h
  have hzero : (3 : K)*x*y*(x+y) = 0 := by linear_combination h
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy) hs) hzero

/-- In Hesse coordinates the Hessian is independent of the original smooth cubic. -/
theorem hesse_determinant (c : ℝ) :
    (216+2*c^3)-c*(-6*c^2) = 8*(c^3+27) := by ring

/-- A non-pure binary form with a double root gives additive scores after one normalization. -/
theorem double_root_score (a b c x y z : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : x*b*c+a*y*c+a*b*z = 0) : x/a+y/b+z/c = 0 := by
  field_simp
  linear_combination h

end TensorFibers
