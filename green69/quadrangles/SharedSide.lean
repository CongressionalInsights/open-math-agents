import Mathlib

/-! Each nontrivial concurrence constraint forbids at most one position of a
shared side mark. Avoid every constraint in a finite family simultaneously. -/
namespace SharedSide
open Finset
open scoped Classical

/-- In an affine chart, det(X(t)-E,O-E) is affine in the side parameter t. -/
theorem moving_side (ax ay bx by_ ex ey ox oy t : ℝ) :
    (ax+t*bx-ex)*(oy-ey) - (ay+t*by_-ey)*(ox-ex) =
    ((ax-ex)*(oy-ey)-(ay-ey)*(ox-ex)) + t*(bx*(oy-ey)-by_*(ox-ex)) := by ring

/-- Applies also to homogeneous line evaluations on a projective pencil A+tB. -/
theorem simultaneously_avoid {ι : Type*} (F : Finset ι) (a b : ι → ℝ)
    (bad : Finset ℝ) (proper : ∀ i ∈ F, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ t : ℝ, t ∉ bad ∧ ∀ i ∈ F, a i + t*b i ≠ 0 := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (bad ∪ F.image (fun i => -a i / b i))
  have outside := Finset.notMem_union.mp ht
  refine ⟨t,outside.1,?_⟩
  intro i hi hz
  by_cases hb : b i = 0
  · have ha := (proper i hi).resolve_right (not_not.mpr hb)
    exact ha (by simpa [hb] using hz)
  · apply outside.2
    exact mem_image.mpr ⟨i,hi,((eq_div_iff hb).2 (by linarith)).symm⟩

end SharedSide
#print axioms SharedSide.moving_side
#print axioms SharedSide.simultaneously_avoid
