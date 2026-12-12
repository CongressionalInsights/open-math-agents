import SimpleSigns
import CloseCoefficients

/-!
# A near embedding extends across finite separable extensions
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Polynomial
variable {A J I : Type} {u : Ultrafilter A}
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] [TopologicalSpace E] [OrderTopology E]
variable {F L : Type} [Field F] [Field L] [Algebra F E]

lemma continue_root (ivt : rootIVT E) {p : F[X]} (sep : p.Separable)
    {x : E} (root : aeval x p = 0) (f : F →+* Ultra u E)
    (near : ∀ r, Near (f r) (algebraMap F E r)) :
    ∃ t : Ultra u E, (p.map f).eval t = 0 := by
  have z : (p.map (algebraMap F E)).eval x = 0 := by
    rw [←eval₂_eq_eval_map]
    exact root
  have s : (p.map (algebraMap F E)).Separable := sep.map
  have d := s.aeval_derivative_ne_zero (x := x) z
  change ((p.map (algebraMap F E)).derivative.eval x) ≠ 0 at d
  obtain ⟨a,b,neg,pos⟩ := double_sign z d
  exact ultra_ivt ivt u (p.map f) _ _ ((eval_near near p a).neg_sign neg)
    ((eval_near near p b).pos_sign pos)

theorem continue_field (ivt : rootIVT E) [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (i : L →ₐ[F] E) (f : F →+* Ultra u E)
    (near : ∀ r, Near (f r) (algebraMap F E r)) :
    ∃ g : L →+* Ultra u E, ∀ r, g (algebraMap F L r) = f r := by
  let b := Field.powerBasisOfFiniteOfSeparable F L
  have sp : (minpoly F b.gen).Separable := Algebra.IsSeparable.isSeparable F b.gen
  have zero : aeval (i b.gen) (minpoly F b.gen) = 0 := by
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨t,ht⟩ := continue_root ivt sp zero f near
  let : Algebra F (Ultra u E) := f.toAlgebra
  have eq : aeval t (minpoly F b.gen) = 0 := by
    rw [←eval₂_eq_eval_map] at ht
    exact ht
  let g := b.lift t eq
  exact ⟨g.toRingHom,g.commutes⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.continue_field
