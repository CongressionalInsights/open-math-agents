import Mathlib

namespace ConicAnchorBoxes

/-- After clearing the two vertical displacements, the parabola test for the
intersection of two connector lines is the determinant of a symmetric matrix. -/
theorem connector_test (x y u v d e : ℝ) :
    (e-d)*(y*e-v*d) - (x*e-u*d)^2 =
    e^2*(y-x^2) + d*e*(2*x*u-y-v) + d^2*(v-u^2) := by ring

/-- Two vanishing translated cone equations give an affine plane. -/
theorem cone_difference (u v w a b c : ℝ) :
    ((u-a)*(w-c)-(v-b)^2) - (u*w-v^2) =
    -c*u+2*b*v-a*w+(a*c-b^2) := by ring

/-- Null and perpendicular to (1,t,t^2) forces the same direction. -/
theorem null_orthogonal (u v w t : ℝ) (hq : u*w-v^2 = 0)
    (hp : w-2*t*v+t^2*u=0) : v=t*u ∧ w=t^2*u := by
  have h : (v-t*u)^2 = 0 := by
    linear_combination u*hp - hq
  have hv : v-t*u = 0 := by nlinarith [sq_nonneg (v-t*u)]
  constructor <;> nlinarith [hv, mul_eq_zero_of_left hv t]

end ConicAnchorBoxes
