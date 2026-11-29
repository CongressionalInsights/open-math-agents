import Std

namespace Erdos101ConicInvolution
open Lean.Grind

variable {K : Type} [Field K]

theorem secant_det (a b u v : K) :
    (b-a)*(v-a*a) - (b*b-a*a)*(u-a) =
      (b-a)*(a*b-u*(a+b)+v) := by grind

theorem projectivity_relation (a b u v : K) :
    (a-u)*b - (u*a-v) = a*b-u*(a+b)+v := by grind

theorem involution_diagonal (u v : K) :
    u*u-v = (0-u)*(0-u)-v := by grind

theorem involution_off_diagonal (u v : K) :
    u*(0-v)+(0-v)*(0-u) = 0 ∧ u+(0-u) = 0 := by grind

-- The condition that the matrix product M_(u,v) G has zero trace.
theorem composition_trace (u v alpha beta gamma delta : K) :
    (u*alpha-v*gamma) + (beta-u*delta) =
      (alpha-delta)*u-gamma*v+beta := by grind

end Erdos101ConicInvolution
