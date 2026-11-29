import Std

namespace Erdos101QuadraticRows
open Lean.Grind

variable {K : Type} [Field K]

def minor3 (x y z : K) : K := (y-x)*(z-x)*(z-y)
def quad (u v w t : K) : K := u+v*t+w*t*t

-- Signed minors of the evaluation matrix with columns 1, t, t².
theorem quadratic_relation (a b c d u v w : K) :
    minor3 b c d * quad u v w a - minor3 a c d * quad u v w b
    + minor3 a b d * quad u v w c - minor3 a b c * quad u v w d = 0 := by
  unfold minor3 quad
  grind

theorem minor_ne_zero (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    minor3 a b c ≠ 0 := by
  unfold minor3
  intro h
  rcases Field.of_mul_eq_zero h with h | h
  · rcases Field.of_mul_eq_zero h with h | h <;> grind
  · grind

-- Products of two affine coordinate functions restrict to quadratics on a line.
theorem coordinate_product (x y z w t : K) :
    (x+y*t)*(z+w*t) = quad (x*z) (x*w+y*z) (y*w) t := by
  unfold quad
  grind

end Erdos101QuadraticRows
