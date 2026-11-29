import Std

namespace Erdos101ParallelTriples
open Lean.Grind

variable {K : Type} [CommRing K]

def det (a b : K × K) : K := a.1*b.2 - a.2*b.1
def shift (a v : K × K) (t : K) : K × K := (a.1+t*v.1, a.2+t*v.2)
def scale (a : K × K) (t : K) : K × K := (t*a.1, t*a.2)

theorem single_direction (a v : K × K) (r s t : K) :
    det (shift a v s) (shift (scale a r) v t) = (t-r*s)*det a v := by
  unfold shift scale det
  grind

theorem pair_directions (u v : K × K) (a b c d s t : K) :
    det (shift (scale u (s*a)) v (t*b)) (shift (scale u (s*c)) v (t*d))
      = s*t*(a*d-b*c)*det u v := by
  unfold det shift scale
  grind

end Erdos101ParallelTriples
