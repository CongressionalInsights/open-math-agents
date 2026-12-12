import PinMotions

/-!
# A generic tuple from the absence of a common rational polynomial
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

open Filter MvPolynomial

variable {I J A : Type} {u : Ultrafilter A}

abbrev GermField (u : Ultrafilter A) := Germ (u : Filter A) ℝ

def liftR (u : Ultrafilter A) (x : A → ℝ) : GermField u := Germ.ofFun x

def constantReal (u : Ultrafilter A) : ℝ →+* GermField u where
  toFun x := liftR u (fun _ => x)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma lift_aeval (x : A → J → ℝ) (F : MvPolynomial J ℚ) :
    aeval (fun i => liftR u (fun s => x s i)) F = liftR u (fun s => aeval (x s) F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ (GermField u))
      ((constantReal u).comp (algebraMap ℚ ℝ))) a
  | add p q hp hq => simp only [map_add,hp,hq];rfl
  | mul_X p i h => simp only [map_mul,aeval_X,h];rfl

abbrev RTest (J : Type) := Finset (MvPolynomial J ℚ)
def observers (J : Type) : Ultrafilter (RTest J) := Ultrafilter.of atTop

theorem independent_lift {X : Type} (val : X → J → ℝ)
    (S : X → Prop) (bad : ∀ F : MvPolynomial J ℚ, F ≠ 0 → ∃ x, S x ∧ aeval (val x) F ≠ 0) :
    ∃ x : RTest J → X, (∀ s, S (x s)) ∧
      AlgebraicIndependent ℚ (fun j => liftR (observers J) fun s => val (x s) j) := by
  let W (s : RTest J) := s.erase 0
  have good (s : RTest J) :
      ∃ x, S x ∧ ∀ p ∈ W s, aeval (val x) p ≠ 0 := by
    obtain ⟨x,h,e⟩ := bad (∏ p ∈ W s, p) (prod_ne_zero_iff.mpr
      (fun _ hp => (mem_erase.mp hp).1))
    rw [map_prod] at e
    exact ⟨x,h,prod_ne_zero_iff.mp e⟩
  choose x h g using good
  refine ⟨x,h,algebraicIndependent_iff.mpr ?_⟩
  intro F zero
  by_contra ne
  rw [lift_aeval (fun s => val (x s))] at zero
  have a : ∀ᶠ s in (observers J : Filter (RTest J)), aeval (val (x s)) F = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp zero
  have b : ∀ᶠ s in (observers J : Filter (RTest J)), F ∈ s :=
    (eventually_ge_atTop ({F} : RTest J)).filter_mono
      (Ultrafilter.of_le atTop) |>.mono fun _ p => p (mem_singleton_self _)
  obtain ⟨s,e,m⟩ := (a.and b).exists
  exact g s F (mem_erase.mpr ⟨ne,m⟩) e

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.independent_lift
