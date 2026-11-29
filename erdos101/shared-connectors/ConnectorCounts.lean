import Mathlib

/-! Count a two-pencil walk with its two original carrier indices retained.
The relations encode moves to a different nonanchor mark. -/
namespace SharedConnectors
open Finset
open scoped Classical

variable {V E : Type*}

/-- For each start mark, the two pencil fibers offer at most four ordered walks.
The two endpoint degrees are multiplicities of original indexed carriers. -/
theorem indexed_walk_bound (P : Finset V) (F : Finset E)
    (slot : E → V) (first second : V → V → Prop) (D : ℕ)
    (inside : ∀ e ∈ F, slot e ∈ P)
    (one : ∀ x ∈ P, (P.filter (first x)).card ≤ 2)
    (two : ∀ u ∈ P, (P.filter (second u)).card ≤ 2)
    (load : ∀ y ∈ P, (F.filter fun e => slot e = y).card ≤ D) :
    (∑ e ∈ F, ∑ u ∈ P.filter (first (slot e)),
       ∑ y ∈ P.filter (second u), (F.filter fun g => slot g = y).card) ≤
       4 * F.card * D := by
  classical
  have inner (u) (hu : u ∈ P) :
      (∑ y ∈ P.filter (second u), (F.filter fun g => slot g = y).card) ≤ 2 * D := by
    calc
      _ ≤ ∑ _y ∈ P.filter (second u), D := sum_le_sum fun y hy => load y (mem_filter.mp hy).1
      _ = (P.filter (second u)).card * D := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (two u hu)
  have outer (e) (he : e ∈ F) :
      (∑ u ∈ P.filter (first (slot e)),
       ∑ y ∈ P.filter (second u), (F.filter fun g => slot g = y).card) ≤ 4 * D := by
    calc
      _ ≤ ∑ _u ∈ P.filter (first (slot e)), 2 * D :=
        sum_le_sum fun u hu => inner u (mem_filter.mp hu).1
      _ = (P.filter (first (slot e))).card * (2 * D) := by simp
      _ ≤ 2 * (2 * D) := Nat.mul_le_mul_right _ (one _ (inside e he))
      _ = _ := by ring
  calc
    _ ≤ ∑ _e ∈ F, 4 * D := sum_le_sum outer
    _ = _ := by simp; ring

/-- Translate the pinned mark to zero. A nondegenerate projectivity through it
has equation c*x*y + d*y - a*x = 0. Off the two pinned fibers this is a line. -/
theorem invert_projectivity (a c d x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    c*x*y + d*y - a*x = 0 ↔ d*(1/x) - a*(1/y) + c = 0 := by
  field_simp [hx,hy]
  constructor <;> intro h <;> linarith

end SharedConnectors
#print axioms SharedConnectors.indexed_walk_bound
#print axioms SharedConnectors.invert_projectivity
