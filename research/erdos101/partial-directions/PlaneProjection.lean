import Std

namespace Erdos101PlaneProjection
open Lean.Grind

variable {K : Type} [CommRing K]

/-- The determinant for projection onto height and a horizontal functional
is the same horizontal functional on the two components of the collinearity test. -/
theorem projected_det (hz kz hx hy kx ky u v : K) :
    hz * (u*kx + v*ky) - kz * (u*hx + v*hy)
      = u * (hz*kx - kz*hx) + v * (hz*ky - kz*hy) := by
  grind

/-- Horizontal sections read a directional difference by a homothety. -/
theorem translated_coordinate (bx ax z lambda t : K) (h : bx - ax = lambda*t)
    (hz : z = lambda) : ax = bx - z*t := by
  grind

end Erdos101PlaneProjection
