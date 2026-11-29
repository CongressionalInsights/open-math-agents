import Std

namespace Erdos101OppositeVertex
open Lean.Grind

variable {K : Type} [CommRing K]

/-- Clear the two row denominators. The shifts along the first
intersection point cancel in the homogeneous second intersection. -/
theorem row_difference (a b h s t : K) :
    t * (a + s*h) - s * (b + t*h) = t*a - s*b := by
  grind

theorem second_secant
    (x y u v s t : K) :
    (t*(x+s)-s*(u+t), t*y-s*v, t-s)
      = (t*x-s*u, t*y-s*v, t-s) := by
  apply Prod.ext
  · grind
  · rfl

end Erdos101OppositeVertex
