import ParametricLimit
import LiftMotions

/-!
# Velocity tests fixing every coordinate with a prescribed scalar value
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance Filter
open scoped Classical
noncomputable section

variable {I J A : Type} {w : Ultrafilter A}

def Frozen (x : I → P) (y : J → ℝ) (u : I → P) :=
  ∀ i b j, atPt (x i) b = y j → atPt (u i) b = 0

def Available (x : I → P) (y : J → ℝ) (i : I) :=
  ∀ v : P, ∃ u, preserves x u ∧ Frozen x y u ∧ u i = v

lemma lift_velocity (x u : A → I → P) (f : GermField w →+* Dual (GermField w))
    (hu : liftPts w u = velocity f ∘ liftPts w x) (i : I) (b : Fin 2) :
    liftR w (fun a => atPt (u a i) b) = (f (liftR w (fun a => atPt (x a i) b))).snd := by
  have e := congrFun hu i
  fin_cases b
  · exact congrArg Prod.fst e
  exact congrArg Prod.snd e

lemma pass_frozen [Finite I] [Finite J] (x u : A → I → P) (y : A → J → ℝ)
    (f : GermField w →+* Dual (GermField w))
    (hu : liftPts w u = velocity f ∘ liftPts w x)
    (fixed : ∀ j, (f (up w y j)).snd = 0) :
    ∀ᶠ a in (w : Filter A), Frozen (x a) (y a) (u a) := by
  unfold Frozen
  refine eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
  simp only [←sub_eq_zero (a := atPt _ _) (b := y _ _)]
  apply pass_test (u := w)
  intro e
  change liftR w (fun a => atPt (x a i) b) - up w y j = 0 at e
  rw [lift_velocity x u f hu,sub_eq_zero.mp e]
  exact fixed j

lemma generic_velocity [Finite I] [Finite J] (x : A → I → P) (y : A → J → ℝ) (i : I)
    (ind : AlgebraicIndependent (↥(IntermediateField.adjoin ℚ (Set.range (up w y))))
      (up w (fun s => atPt (x s i)))) :
    ∃ a, Available (x a) (y a) i := by
  by_contra! none
  unfold Available at none
  push Not at none
  choose v bad using none
  obtain ⟨f,hf,hc,e⟩ := free_motion ind (up w (fun a => atPt (v a)))
  obtain ⟨u,hu⟩ := represent w (velocity f ∘ liftPts w x)
  have fixed (j) : (f (up w y j)).snd = 0 :=
    hc ⟨up w y j,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j)⟩
  have ev (b) : ∀ᶠ a in (w : Filter A), atPt (u a i) b = atPt (v a) b :=
    Germ.coe_eq.mp ((lift_velocity x u f hu i b).trans (e b))
  obtain ⟨a,p,g,v₁,v₂⟩ := ((pass_motion x u f hf hu).and
    ((pass_frozen x u y f hu fixed).and ((ev 0).and (ev 1)))).exists
  exact bad a (u a) p g (Prod.ext v₁ v₂)

theorem finite_rules (I J : Type) [Finite I] [Finite J] (i : I) :
    ∃ D : Finset (Rule J), ∀ x : I → P, ∀ y : J → ℝ,
      ¬Available x y i → ∃ F ∈ D, detects y (atPt (x i)) F := by
  by_contra! h
  choose x y bad no using h
  let w := Ultrafilter.of (atTop : Filter (Finset (Rule J)))
  have miss (F : Rule J) : ∀ᶠ s in (w : Filter (Finset (Rule J))),
      ¬detects (y s) (atPt (x s i)) F :=
    ((eventually_ge_atTop ({F} : Finset (Rule J))).filter_mono
      (Ultrafilter.of_le atTop)).mono fun s a => no s F (a (mem_singleton_self _))
  obtain ⟨s,t⟩ := generic_velocity x y i (independent_over _ _ miss)
  exact bad s t

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.finite_rules
