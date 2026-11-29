import Std

namespace Erdos101PrescribedShapes
open Lean.Grind

/-- Coordinate identity to sum over the ambient Euclidean coordinates. -/
theorem outer_square {R : Type} [CommRing R] (p q t : R) :
    (p-t*(q-p))^2 =
      p^2 + t*(p^2-q^2) + t*(1+t)*(q-p)^2 := by grind

/-- For the affine parameters (-t,0,1,1+t), the span numerator and denominator
are t² times the squared gap and -(1+2t) times the squared gap. -/
theorem shape_products {R : Type} [CommRing R] (p q t : R) :
    let a := p-t*(q-p)
    let d := q+t*(q-p)
    (d-q)*(p-a) = t^2*(q-p)^2 ∧
    (d-a)*(p-q) = -(1+2*t)*(q-p)^2 := by grind

/-- Clearing denominators for the swaps of the middle and the first two marks. -/
theorem reorder {R : Type} [CommRing R] (a b c d : R) :
    (d-b)*(c-a) = (d-c)*(b-a)-(d-a)*(b-c) ∧
    (d-b)*(a-c) = (d-a)*(b-c)-(d-c)*(b-a) := by grind

/-- Finite inequalities needed to absorb the loss in the shell and distance
pigeonholes. Here 1/k is the requested exponent loss. -/
theorem exponent_slack (k h D : Nat) (hh : 4*k ≤ h) (hk : 1 ≤ k)
    (hd : 48*k ≤ D) :
    (2*k-1)*((h+1)*D) + k*(12*h) < 2*k*h*D := by
  have hpos : 0 < h := by omega
  have hs : k*(12*h)*4 ≤ h*D := by
    calc
      k*(12*h)*4 = h*(48*k) := by grind
      _ ≤ h*D := Nat.mul_le_mul_left _ hd
  have ht : 4*((2*k-1)*D) ≤ 2*(h*D) := by
    have h0 : 4*(2*k-1) ≤ 2*h := by omega
    calc
      4*((2*k-1)*D) = (4*(2*k-1))*D := by grind
      _ ≤ (2*h)*D := Nat.mul_le_mul_right _ h0
      _ = 2*(h*D) := by grind
  have hprod : 0 < h*D := Nat.mul_pos hpos (by omega)
  have split : (2*k-1)*((h+1)*D) + h*D =
      2*k*h*D + (2*k-1)*D := by
    have he : 2*k-1+1=2*k := by omega
    calc
      _ = (2*k-1+1)*h*D + (2*k-1)*D := by
        generalize 2*k-1=s
        grind
      _ = _ := by rw [he]
  omega
end Erdos101PrescribedShapes
