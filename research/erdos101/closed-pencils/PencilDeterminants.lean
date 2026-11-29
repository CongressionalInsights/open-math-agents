import Std

namespace Erdos101ClosedPencils
open Lean.Grind

variable {K : Type} [CommRing K]

abbrev Vec (K : Type) := K × K × K

def det (a b c : Vec K) : K :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1)
  - a.2.1 * (b.1 * c.2.2 - b.2.2 * c.1)
  + a.2.2 * (b.1 * c.2.1 - b.2.1 * c.1)

def shift (a b : Vec K) (s : K) : Vec K :=
  (a.1+s*b.1, a.2.1+s*b.2.1, a.2.2+s*b.2.2)

theorem collinear_base (p w a : Vec K) (r l s t u : K) :
    det (shift p a (l*s)) (shift (shift p w 1) a (l*t))
      (shift (shift p w r) a (l*u))
    = l * ((u-s)-r*(t-s)) * det p w a := by
  unfold det shift
  grind

theorem common_base (p a b : Vec K) (l m s t u v : K) :
    det p (shift (shift p a (l*s)) b (m*t)) (shift (shift p a (l*u)) b (m*v))
    = l*m*(s*v-t*u)*det p a b := by
  unfold det shift
  grind

theorem parallel_base (p h a : Vec K) (r l s t : K) :
    det h (shift p a (l*s)) (shift (shift p h r) a (l*t))
    = l*(t-s)*det h p a := by
  unfold det shift
  grind

end Erdos101ClosedPencils
