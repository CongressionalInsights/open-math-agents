import GenericTuple
import MovingJoins

/-!
# Lifting a point outside finite lists of polynomial tests over given scalar parameters
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance Filter
open scoped Classical
noncomputable section

variable {I J A : Type} {w : Ultrafilter A}

abbrev Rule (J : Type) := MvPolynomial (Fin 2) (MvPolynomial J ℚ)

def specialize {L : Type} [Field L] [CharZero L] (y : J → L) (F : Rule J) :=
  MvPolynomial.map (aeval (R := ℚ) y).toRingHom F

def detects (y : J → ℝ) (x : Fin 2 → ℝ) (F : Rule J) :=
  specialize y F ≠ 0 ∧ eval x (specialize y F) = 0

def up (w : Ultrafilter A) {B : Type} (x : A → B → ℝ) (i : B) := liftR w fun a => x a i

lemma up_eval (x : A → Fin 2 → ℝ) (y : A → J → ℝ) (F : Rule J) :
    eval (up w x) (specialize (up w y) F) =
      liftR w (fun s => eval (x s) (specialize (y s) F)) := by
  induction F using MvPolynomial.induction_on with
  | C p =>
    simp only [specialize,map_C,eval_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    exact lift_aeval y p
  | add p q a b =>
    unfold specialize at a b ⊢
    simp only [map_add,a,b]
    rfl
  | mul_X p i a =>
    unfold specialize at a ⊢
    simp only [map_mul,map_X,eval_X,a]
    rfl

lemma up_test (x : A → Fin 2 → ℝ) (y : A → J → ℝ) (F : Rule J)
    (escape : ∀ᶠ s in (w : Filter A), ¬detects (y s) (x s) F)
    (z : eval (up w x) (specialize (up w y) F) = 0) :
    specialize (up w y) F = 0 := by
  rw [up_eval] at z
  have e : ∀ᶠ s in (w : Filter A), eval (x s) (specialize (y s) F) = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp z
  ext m
  rw [specialize,coeff_map,coeff_zero]
  change aeval (up w y) (coeff m F) = 0
  rw [show up w y = (fun i => liftR w (fun a => y a i)) by rfl, lift_aeval y]
  apply Germ.coe_eq.mpr
  filter_upwards [escape,e] with s esc h
  have o : specialize (y s) F = 0 := by_contra fun d => esc ⟨d,h⟩
  have eq := congrArg (coeff m) o
  rw [specialize,coeff_map,coeff_zero] at eq
  exact eq

lemma independent_over (x : A → Fin 2 → ℝ) (y : A → J → ℝ)
    (escape : ∀ F : Rule J, ∀ᶠ s in (w : Filter A), ¬detects (y s) (x s) F) :
    AlgebraicIndependent (↥(IntermediateField.adjoin ℚ (Set.range (up w y)))) (up w x) := by
  apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
  rw [Algebra.adjoin_range_eq_range_aeval]
  let a := aeval (R := ℚ) (up w y)
  have sur : Function.Surjective a.rangeRestrict.toRingHom := by
    intro b
    obtain ⟨p,hp⟩ := b.property
    exact ⟨p,Subtype.ext hp⟩
  refine algebraicIndependent_iff.mpr ?_
  intro F e
  obtain ⟨P,rfl⟩ := map_surjective a.rangeRestrict.toRingHom sur F
  have mapF : MvPolynomial.map (algebraMap (↥a.range) (GermField w))
      (MvPolynomial.map a.rangeRestrict.toRingHom P) = specialize (up w y) P := by
    rw [MvPolynomial.map_map]
    rfl
  have h := (aeval_map_algebraMap (GermField w) (up w x)
    (MvPolynomial.map a.rangeRestrict.toRingHom P)).trans e
  rw [mapF] at h
  have t := up_test x y P (escape P) h
  ext m
  rw [coeff_map,coeff_zero]
  have z := congrArg (coeff m) t
  rw [specialize,coeff_map,coeff_zero] at z
  exact z

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.independent_over
