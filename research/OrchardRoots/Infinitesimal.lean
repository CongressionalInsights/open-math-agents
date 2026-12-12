import Mathlib

/-!
# Infinitesimal motion of two independent coordinates

A point of a characteristic zero field extension can be moved to first order
in any prescribed direction on a tuple of algebraically independent entries.
The coefficient field stays fixed. This uses the lifting property for a
square-zero ideal, with no bound on the transcendence degree of the extension.
-/

namespace OrchardRoots.Motion
open TrivSqZeroExt MvPolynomial
noncomputable section

variable {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]

lemma field_smooth (K L : Type*) [Field K] [CharZero K] [Field L] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma smooth_adjoin (K : Type*) [Field K] [CharZero K] [Algebra K L] (s : Set L) :
    Algebra.FormallySmooth (Algebra.adjoin K s) L := by
  have : Algebra.FormallySmooth (Algebra.adjoin K s) (IntermediateField.adjoin K s) :=
    .of_isLocalization (nonZeroDivisors _)
  have := field_smooth (IntermediateField.adjoin K s) L
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin K s) _

abbrev Dual (T : Type*) := TrivSqZeroExt T T

lemma extend_dual {B : Type*} [CommRing B] [Algebra B L] [Algebra.FormallySmooth B L]
    (g : B →+* Dual L) (hg : ∀ x, (g x).fst = algebraMap B L x) :
    ∃ f : L →+* Dual L, (∀ x, (f x).fst = x) ∧
      ∀ x, f (algebraMap B L x) = g x := by
  let : Algebra B (Dual L) := g.toAlgebra
  let π : Dual L →ₐ[B] L :=
    { (fstHom L L L).toRingHom with
      commutes' := hg }
  have hp : Function.Surjective π := fun x => ⟨(x,0),rfl⟩
  have hn : IsNilpotent (RingHom.ker (π : Dual L →+* L)) :=
    ⟨2,kerIdeal_sq L L⟩
  let F := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B L) π hp hn
  exact ⟨F.toRingHom,fun x => Algebra.FormallySmooth.liftOfSurjective_apply
    (AlgHom.id B L) π hp hn x, F.commutes⟩

theorem free_motion {ι : Type*} {x : ι → L} (h : AlgebraicIndependent K x)
    (v : ι → L) :
    ∃ f : L →+* Dual L, (∀ y, (f y).fst = y) ∧
      (∀ a : K, (f (algebraMap K L a)).snd = 0) ∧ ∀ i, (f (x i)).snd = v i := by
  let u : ι → Dual L := fun i => (x i,v i)
  let g := (aeval (R := K) u).comp h.aevalEquiv.symm.toAlgHom
  have e : (fstHom K L L).comp (aeval u) = (aeval (R := K) x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  have tr : ∀ a, (g.toRingHom a).fst = algebraMap (Algebra.adjoin K (Set.range x)) L a := by
    intro a
    obtain ⟨p,rfl⟩ := h.aevalEquiv.surjective a
    change ((fstHom K L L).comp (aeval u)) (h.aevalEquiv.symm (h.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply,e]
    exact (h.aevalEquiv_apply_coe p).symm
  have := smooth_adjoin K (Set.range x)
  obtain ⟨f,hf,ef⟩ := extend_dual g.toRingHom tr
  refine ⟨f,hf,?_,?_⟩
  · intro a
    have eq := ef (algebraMap K _ a)
    rw [← IsScalarTower.algebraMap_apply] at eq
    rw [eq]
    change (g _).snd = 0
    rw [g.commutes]
    rfl
  · intro i
    have eq := ef (h.aevalEquiv (X i))
    change f (↑(h.aevalEquiv (X i))) = aeval u (h.aevalEquiv.symm (h.aevalEquiv (X i))) at eq
    rw [h.aevalEquiv_apply_coe,aeval_X,AlgEquiv.symm_apply_apply,aeval_X] at eq
    rw [eq]
    rfl
end
end OrchardRoots.Motion
#print axioms OrchardRoots.Motion.free_motion
