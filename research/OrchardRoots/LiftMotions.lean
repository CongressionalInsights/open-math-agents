import GenericTuple

/-!
# Passing all collinearity constraints and velocities back to one real sample
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

open Filter MvPolynomial

variable {I J A : Type} {u : Ultrafilter A}

def liftPts (u : Ultrafilter A) (x : A → I → Vector2) (i : I) :=
  (liftR u (fun s => (x s i).1), liftR u (fun s => (x s i).2))

lemma represent (u : Ultrafilter A) (v : I → GermField u × GermField u) :
    ∃ w : A → I → Vector2, liftPts u w = v := by
  have rep (b : GermField u) : ∃ g : A → ℝ, liftR u g = b :=
    Germ.inductionOn b fun g => ⟨g,rfl⟩
  choose g h using rep
  refine ⟨fun s i => (g (v i).1 s,g (v i).2 s),?_⟩
  funext i
  exact Prod.ext (h _) (h _)

lemma pass_test {a b : A → ℝ} (h : liftR u a = 0 → liftR u b = 0) :
    ∀ᶠ s in (u : Filter A), a s = 0 → b s = 0 := by
  by_cases z : ∀ᶠ s in (u : Filter A), a s = 0
  · have g : ∀ᶠ s in (u : Filter A), b s = 0 := (Germ.coe_eq (g := fun _ => 0)).mp
      (h ((Germ.coe_eq (g := fun _ => 0)).mpr z))
    exact g.mono fun _ e _ => e
  exact (Ultrafilter.eventually_not.mpr z).mono fun _ e a => (e a).elim

lemma pass_motion [Finite I] (x y : A → I → Vector2)
    (f : GermField u →+* Motion.Dual (GermField u)) (hf : ∀ a, (f a).fst = a)
    (hy : liftPts u y = velocity f ∘ liftPts u x) :
    ∀ᶠ s in (u : Filter A), preserves (x s) (y s) := by
  unfold preserves
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  apply pass_test (u := u)
  change triple (liftPts u x i) (liftPts u x j) (liftPts u x k) = 0 →
    tangent (liftPts u x i) (liftPts u x j) (liftPts u x k)
      (liftPts u y i) (liftPts u y j) (liftPts u y k) = 0
  rw [hy]
  exact fun e => tangent_zero e f hf

lemma pass_values [Finite J] (x y : A → I → Vector2) (l : J → I) (c : J → Bool)
    (v : A → J → ℝ) (f : GermField u →+* Motion.Dual (GermField u))
    (hy : liftPts u y = velocity f ∘ liftPts u x)
    (fv : ∀ j, (f (liftR u (fun s => choice (x s) l c j))).snd =
      liftR u (fun s => v s j)) :
    ∀ᶠ s in (u : Filter A), choice (y s) l c = v s := by
  have h (j : J) : liftR u (fun s => choice (y s) l c j) = liftR u (fun s => v s j) := by
    rw [←fv j]
    have a := congrFun hy (l j)
    unfold choice coord
    cases c j
    · exact congrArg Prod.snd a
    exact congrArg Prod.fst a
  exact (eventually_all.mpr fun j => Germ.coe_eq.mp (h j)).mono fun _ e => funext e

theorem limit_free [Finite I] [Finite J] (x : A → I → Vector2) (l : J → I) (c : J → Bool)
    (ind : AlgebraicIndependent ℚ (fun j => liftR u (fun s => choice (x s) l c j))) :
    ∃ s, Free (x s) l c := by
  by_contra! none
  unfold Free at none
  push Not at none
  choose v bad using none
  obtain ⟨f,hf,_,fv⟩ := Motion.free_motion ind (fun j => liftR u (fun s => v s j))
  obtain ⟨y,hy⟩ := represent u (velocity f ∘ liftPts u x)
  obtain ⟨s,h,g⟩ := ((pass_motion x y f hf hy).and (pass_values x y l c v f hy fv)).exists
  exact bad s (y s) h g

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.limit_free
