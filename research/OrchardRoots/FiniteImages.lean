import NoReturn
import ContinueRoot
import CloseBasis

/-!
# Changing all transcendental entries of a finite real diagram simultaneously
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

variable {A J I : Type} {u : Ultrafilter A}
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
variable {K : Type} [Field K] [Algebra K E]

/-- All old equations and inequations on the entries are preserved by
the embedding. Entries of the coefficient field remain unchanged.
Every entry transcendental over it avoids every old constant. -/
theorem finite_images (K : Type) [Field K] [Algebra K E] [Finite I]
    (ivt : rootIVT E) (d : I → E) :
    ∃ (A : Type) (u : Ultrafilter A) (H : Subfield E) (v : I → H) (g : H →+* Ultra u E),
      ∀ j, H.subtype (v j) = d j ∧
      (∀ k, d j = algebraMap K E k → g (v j) = constMap u E (d j)) ∧
      (Transcendental K (d j) → ∀ e, g (v j) ≠ constMap u E e) := by
  let : TopologicalSpace E := Preorder.topology E
  have : OrderTopology E := ⟨rfl⟩
  obtain ⟨ι,b,h⟩ := exists_isTranscendenceBasis' K E
  obtain ⟨A,w,z,fresh,near⟩ := fresh_basis b
  let : Algebra E (Ultra w E) := (constMap w E).toAlgebra
  let : Algebra K (Ultra w E) := ((constMap w E).comp (algebraMap K E)).toAlgebra
  let : SMul E (Ultra w E) := Algebra.toSMul
  let : SMul K (Ultra w E) := Algebra.toSMul
  have : IsScalarTower K E (Ultra w E) := IsScalarTower.of_algebraMap_eq (R := K) (S := E) (A := Ultra w E) (fun _ => rfl)
  have old : AlgebraicIndependent E z := fresh
  have s := AlgebraicIndependent.restrictScalars (algebraMap K E).injective old
  let F := spanField K b
  let H := IntermediateField.adjoin F (Set.range d)
  have : Algebra.IsAlgebraic F E := h.isAlgebraic_field
  have : FiniteDimensional F H := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨g,ext⟩ := continue_field ivt H.val (morph h.1 s).toRingHom
    (morph_near h.1 s (fun _ => rfl) near)
  let v : I → H := fun j => ⟨d j,IntermediateField.subset_adjoin F _ (Set.mem_range_self j)⟩
  refine ⟨A,w,H.toSubfield,v,g,fun j => ⟨rfl,?_,?_⟩⟩
  · intro k eq
    have e : v j = algebraMap F H (algebraMap K F k) := by
      apply Subtype.ext
      exact eq.trans (IsScalarTower.algebraMap_apply K F E k)
    rw [e,eq]
    exact send_base h.1 s ext k
  intro tr e
  exact no_return h.1 s old ext H.val (d := v j) tr
    (Algebra.IsAlgebraic.isAlgebraic _) e

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.finite_images
