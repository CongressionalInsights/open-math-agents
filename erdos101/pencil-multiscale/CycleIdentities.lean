import Std

namespace Erdos101GainCycles
open Lean.Grind

/-- In homogeneous coordinates the difference of the two scaled splitter
vectors is the same point on the anchor line, up to overall scale. -/
theorem pole_coordinate {R : Type} [CommRing R]
    (a a' b b' c g g' t t' : R)
    (h : c = g*a + t*b) (h' : c = g'*a' + t'*b') :
    t'*b' - t*b = g*a - g'*a' := by grind

/-- A balanced rectangle is proportionality of its anchor coefficients. -/
theorem pole_minor {R : Type} [CommRing R] (g h k l : R) :
    g*(-l) - k*(-h) = k*h - g*l := by grind

/-- Cleared denominators for the rectangle on the cuspidal cubic. -/
theorem cubic_rectangle {R : Type} [CommRing R] (a b x y : R) :
    ((a+2*x)*(2*b+x))*((2*a+y)*(b+2*y))
      - ((a+2*y)*(2*b+y))*((2*a+x)*(b+2*x))
    = 6*(a-b)*(x-y)*(x*y-a*b) := by grind

/-- The exact finite bound after Melchior's inequality and pair counting. -/
theorem four_line_bound (n ordinary triple four selected : Nat)
    (hmel : 3 + four ≤ ordinary) (hsub : selected ≤ four)
    (hpairs : n*(n-1) = 2*ordinary + 6*triple + 12*four) :
    14*selected + 6*triple + 6 ≤ n*(n-1) := by omega

end Erdos101GainCycles
