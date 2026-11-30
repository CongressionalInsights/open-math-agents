import Mathlib

namespace ConicStabilizers

/-- The trace of the product of three center involution representatives is the
coordinate determinant of the three centers. -/
theorem triple_trace (x y z u v w a b c : ℝ) :
    ((x*u-y*w)*a + (-x*v+y*u)*c) +
    ((z*u-x*w)*(-b) + (-z*v+x*u)*(-a)) =
    x*(w*b-v*c) + y*(u*c-w*a) + z*(v*a-u*b) := by ring

/-- The trace of the product of two center matrices is twice the polar pairing. -/
theorem pair_trace (x y z u v w : ℝ) :
    (x*u-y*w) + (-z*v+x*u) = 2*(x*u-(y*w+z*v)/2) := by ring

/-- Squaring the polar pairing minus the two norms detects tangency of
the joining line to the conic. The right side is its binary discriminant. -/
theorem tangent_discriminant (x y z u v w : ℝ) :
    (2*x*u-y*w-z*v)^2 - 4*(x^2-y*z)*(u^2-v*w) =
    (y*w-z*v)^2 - 4*(z*u-x*w)*(x*v-y*u) := by ring

end ConicStabilizers
