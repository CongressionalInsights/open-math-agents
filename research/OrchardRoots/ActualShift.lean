import IncidenceShape
import FiniteImages

/-!
# A placement outside prescribed finite lists in the given ordered field
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

variable {A J I : Type} {u : Ultrafilter A}
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]

theorem actual_shift (K : Type) [Field K] [Algebra K E] [Finite I] [Finite J]
    (ivt : rootIVT E) (x : Coord I E) (R : I → Fin 2 → J → E) :
    ∃ y : Coord I E, Shape x y ∧
      (∀ i b, IsAlgebraic K (x i b) → y i b = x i b) ∧
      (∀ i b, Transcendental K (x i b) → ∀ j, y i b ≠ R i b j) := by
  let F := algebraicClosure K E
  let d (i : I × Fin 2) := x i.1 i.2
  obtain ⟨A,w,H,v,g,s⟩ := finite_images F ivt d
  obtain ⟨y,eq⟩ := represent_coords (u := w) (fun i b => g (v (i,b)))
  have shape : Shape (lift w (fun _ => x)) (lift w y) := by
    rw [eq]
    exact shape_map (fun i b => v (i,b)) ((constMap w E).comp H.subtype) g
      (fun i b => congrArg (constMap w E) (s (i,b)).1)
  have fixed : ∀ᶠ a in (w : Filter A), ∀ i b, IsAlgebraic K (x i b) → y a i b = x i b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    by_cases h : IsAlgebraic K (x i b)
    · have e : lift w y i b = constMap w E (x i b) := by
        rw [eq]
        exact (s (i,b)).2.1 ⟨x i b,mem_algebraicClosure_iff.mpr h⟩ rfl
      exact (Germ.coe_eq.mp e).mono fun _ r _ => r
    exact Eventually.of_forall fun _ p => (h p).elim
  have different : ∀ᶠ a in (w : Filter A), ∀ i b, Transcendental K (x i b) →
      ∀ j, y a i b ≠ R i b j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    by_cases h : Transcendental K (x i b)
    · have t : Transcendental F (d (i,b)) := fun p => h (p.restrictScalars K)
      have e (j : J) : lift w y i b ≠ constMap w E (R i b j) := by
        rw [eq]
        exact (s (i,b)).2.2 t _
      have ne : ∀ᶠ a in (w : Filter A), ∀ j, y a i b ≠ R i b j :=
        eventually_all.mpr fun j => Ultrafilter.eventually_not.mpr fun hh => e j (Germ.coe_eq.mpr hh)
      exact ne.mono fun _ r _ => r
    exact Eventually.of_forall fun _ p => (h p).elim
  obtain ⟨a,good⟩ := ((pass_shape shape).and (fixed.and different)).exists
  exact ⟨y a,good⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.actual_shift
