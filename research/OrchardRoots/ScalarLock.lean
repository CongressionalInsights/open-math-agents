import TestList
import CoverCount

/-!
# Recovering a frozen scalar from a finite list of rational polynomial tests
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance Filter Web
open scoped Classical
noncomputable section

variable {I J A : Type} {w : Ultrafilter A}

def Locked (x : I → P) (y : J → ℝ) (i : I) (b : Fin 2) :=
  ∀ u, preserves x u → Frozen x y u → atPt (u i) b = 0

lemma generic_unlock [Finite I] [Finite J] (x : A → I → P) (y : A → J → ℝ) (z : A → ℝ)
    (i : I) (b : Fin 2)
    (ind : AlgebraicIndependent (↥(IntermediateField.adjoin ℚ (Set.range (up w y))))
      (up w (fun s => atPt (atPt (x s i) b,z s)))) :
    ∃ a, ¬Locked (x a) (y a) i b := by
  by_contra! all
  obtain ⟨f,hf,hc,e⟩ := free_motion ind (fun _ => 1)
  obtain ⟨u,hu⟩ := represent w (velocity f ∘ liftPts w x)
  have fixed (j) : (f (up w y j)).snd = 0 :=
    hc ⟨up w y j,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j)⟩
  have ev : ∀ᶠ a in (w : Filter A), atPt (u a i) b = 1 :=
    Germ.coe_eq.mp ((lift_velocity x u f hu i b).trans (e 0))
  obtain ⟨a,p,g,r⟩ := ((pass_motion x u f hf hu).and
    ((pass_frozen x u y f hu fixed).and ev)).exists
  exact zero_ne_one ((all a (u a) p g).symm.trans r)

theorem lock_rules (I J : Type) [Finite I] [Finite J] (i : I) (b : Fin 2) :
    ∃ D : Finset (Rule J), ∀ x : I → P, ∀ y : J → ℝ, ∀ z : ℝ,
      Locked x y i b → ∃ F ∈ D, detects y (atPt (atPt (x i) b,z)) F := by
  by_contra! h
  choose x y z locked no using h
  let w := Ultrafilter.of (atTop : Filter (Finset (Rule J)))
  have miss (F : Rule J) : ∀ᶠ s in (w : Filter (Finset (Rule J))),
      ¬detects (y s) (atPt (atPt (x s i) b,z s)) F :=
    ((eventually_ge_atTop ({F} : Finset (Rule J))).filter_mono
      (Ultrafilter.of_le atTop)).mono fun s a => no s F (a (mem_singleton_self _))
  obtain ⟨s,t⟩ := generic_unlock x y z i b (independent_over _ _ miss)
  exact t (locked s)

def listed (D : Finset (Rule J)) (y : J → ℝ) (t : ℝ) :=
  ∀ s : ℝ, value (curve D y) (t,s) = 0

lemma few_listed (D : Finset (Rule J)) (y : J → ℝ) (X : Finset ℝ)
    (h : ∀ t ∈ X, listed D y t) : X.card ≤ degree D := by
  rcases X.eq_empty_or_nonempty with rfl|ne
  · exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr ne)
  have f : X.card * X.card ≤ (scalarGrid X (curve D y)).card := by
    rw [←card_product]
    refine card_le_card_of_injOn (fun p => atPt p) ?_ ?_
    · intro p hp
      obtain ⟨l,r⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h _ l p.2⟩
      intro b
      fin_cases b
      · exact l
      exact r
    intro p _ q _ e
    exact Prod.ext (congrFun e 0) (congrFun e 1)
  exact f.trans ((grid_bound X (curve_ne D y)).trans (Nat.mul_le_mul_right _ (curve_degree D y)))

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.lock_rules
#print axioms OrchardRoots.Freeze.few_listed
