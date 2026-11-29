import Std

namespace Erdos101FixedShape
open Lean.Grind

/-- Numerator identity relating the paper's ordered cross-ratio to the
slope-frame parameter in the merged R7.H2.R2 reduction. -/
theorem frame_identity {R : Type} [CommRing R] (a b c d : R) :
    (d-c)*(b-a) - (d-a)*(b-c) = (d-b)*(c-a) := by grind

/-- With the distinguished boundary abscissa zero, the old cross-ratio
is the new affine division ratio after taking reciprocal abscissas. -/
theorem reciprocal_fiber {R : Type} [Field R] (b c d : R)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (d⁻¹-c⁻¹)*(d*(b-c)) = (b⁻¹-c⁻¹)*((d-c)*b) := by
  have h1 := Field.mul_inv_cancel hb
  have h2 := Field.mul_inv_cancel hc
  have h3 := Field.mul_inv_cancel hd
  grind

/-- In the canonical horizontal/vertical/negative-diagonal frame the first
two rays meet at (x1,y0). The third ray passes through it at one slope only. -/
theorem canonical_center {R : Type} [CommRing R] (x y u v s0 s1 s2 : R) :
    ((x+s1*u)+(y+s0*v))-((x+s2*u)+(y+s2*v)) =
    (s1-s2)*u + (s0-s2)*v := by grind

theorem unique_carrier_direction {R : Type} [Field R] (a b u v U V : R)
    (hn : b ≠ 0) (h : a*u+b*v=0) (h' : a*U+b*V=0) : u*V=U*v := by
  have prod : b*(u*V-U*v)=0 := by grind
  rcases Field.of_mul_eq_zero prod with h0 | h0
  · exact False.elim (hn h0)
  · grind

end Erdos101FixedShape
