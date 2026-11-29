import Std

namespace Erdos101DoublePole
open Lean.Grind

/-- The diagonal determinant written as the minor of the two local ratios. -/
theorem diagonal {R : Type} [CommRing R] (x y X Y : R) :
    x*(-Y) - y*(-X) = y*X - x*Y := by grind

/-- Multiplying the two matched ratios or the two crossed ratios gives
the same result after clearing the nonzero denominators. -/
theorem swapping {R : Type} [CommRing R] (x y X Y : R) :
    (x*Y)*(y*X) = (x*X)*(y*Y) := by grind

/-- In an affine chart with the anchor axis at infinity, assign two
arbitrary nonzero slopes u and v to the matched connectors. -/
theorem prescribed_slopes {R : Type} [CommRing R] (x y p u v : R) :
    (y-u)-y = u*(x-(x+1)) ∧
    (y-p*v)-y = v*(x-(x+p)) := by grind

/-- A class with e edges, h listed endpoints, and at most k^2 edges
accounts for at most k*h double-listed edges, using linearity. -/
theorem double_list_bound (m e h k : Nat) (hm : m ≤ e)
    (hpair : m ≤ h*h) (he : e ≤ k*k) : m ≤ k*h := by
  by_cases hk : k ≤ h
  · exact Nat.le_trans (Nat.le_trans hm he) (Nat.mul_le_mul_left k hk)
  · exact Nat.le_trans hpair (Nat.mul_le_mul_right h (by omega))

end Erdos101DoublePole
