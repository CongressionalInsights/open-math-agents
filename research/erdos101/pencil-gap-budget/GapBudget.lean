import Std

namespace Erdos101GapBudget
open Lean.Grind

/-- Cleared denominators for the change of the original affine coordinate
when moving vertically in the chart of two fourth centers. -/
theorem vertical_difference {R : Type} [CommRing R]
    (a b c d e f x y₁ y₂ : R) :
    (a*x+b*y₂+c)*(d*x+e*y₁+f) - (a*x+b*y₁+c)*(d*x+e*y₂+f)
      = (y₂-y₁)*(b*(d*x+e*y₁+f)-e*(a*x+b*y₁+c)) := by
  grind

/-- Numerical contradiction for four equal strips of size at least 32. -/
theorem balanced_cutoff (m edges deficit : Nat) (hm : 32 ≤ m)
    (hedges : 29*m*m ≤ 32*edges + 32*m)
    (hdeficit : 32*deficit ≤ 3*m*m)
    (hbudget : edges*edges ≤ 8*m*m*deficit) : False := by
  have hsize : 32*m ≤ m*m := Nat.mul_le_mul_right m hm
  have hlower : 28*(m*m) ≤ 32*edges := by
    have h : 29*(m*m) ≤ 32*edges + m*m := by
      calc
        _ = 29*m*m := by grind
        _ ≤ 32*edges+32*m := hedges
        _ ≤ 32*edges+m*m := Nat.add_le_add_left hsize _
    omega
  have hscaled : 7*(m*m) ≤ 8*edges := by omega
  have hsquare := Nat.mul_le_mul hscaled hscaled
  have hupperDef := Nat.mul_le_mul_left (16*(m*m)) hdeficit
  have hupperBudget := Nat.mul_le_mul_left 64 hbudget
  have hL : 49*((m*m)*(m*m)) ≤ 64*(edges*edges) := by grind
  have hU : 64*(edges*edges) ≤ 48*((m*m)*(m*m)) := by
    calc
      _ ≤ 64*(8*m*m*deficit) := hupperBudget
      _ = (16*(m*m))*(32*deficit) := by grind
      _ ≤ (16*(m*m))*(3*m*m) := hupperDef
      _ = _ := by grind
  have hpositive : 0 < (m*m)*(m*m) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  omega

end Erdos101GapBudget
