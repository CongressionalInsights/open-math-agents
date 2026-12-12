import SmallSides
import RegionPaths

/-!
# A common set containing all sign changes in almost the entire family
-/

namespace OrchardRoots.Depth
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Zone.Wires

variable {α β γ : Type} {A B : Finset α} {T U V : Finset β} {R : Finset γ}
  {f : Wires α} {g : Wires γ} {x y : β → α} {v h : β → ℝ}
  {p q : α} {i j : β} {a b c : γ} {k m n d D : ℕ} {w s t z : ℝ}
  {P : ℝ → ℝ → Prop}
open scoped symmDiff
open Belt (region)
variable {S X Y Z : Finset α}


lemma popular {F : β → Finset α} (S : Finset α)
    (small : ∀ i ∈ T, (F i).card ≤ D) (k : ℕ) :
    ∃ Z ⊆ S, k*Z.card ≤ T.card*D ∧
      ∀ p ∈ S \ Z, (T.filter fun i => p ∈ F i).card ≤ k := by
  let R := fun (p : α) i => p ∈ F i
  let Z := S.filter fun p => k < (T.filter (R p)).card
  refine ⟨Z,filter_subset ..,?_,?_⟩
  · have count : ∑ p ∈ Z, (T.filter (R p)).card =
        ∑ i ∈ T, (Z.filter fun p => R p i).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    have le (i) (a : i ∈ T) : (Z.filter fun p => R p i).card ≤ D :=
      (card_le_card (show (Z.filter fun p => R p i) ⊆ F i from
        fun _ e => (mem_filter.mp e).2)).trans (small i a)
    have hi := sum_le_sum le
    rw [sum_const,smul_eq_mul,←count] at hi
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact (sum_le_sum fun p a => (mem_filter.mp a).2.le).trans hi
  intro p a
  obtain ⟨b,c⟩ := mem_sdiff.mp a
  exact le_of_not_gt fun w => c (mem_filter.mpr ⟨b,w⟩)

lemma dev_inside (f : Wires α) (xs : X ⊆ S) (v h : β → ℝ) (i : β) :
    dev f S X v h i ⊆ S := by
  intro p a
  rcases mem_symmDiff.mp a with ⟨l,_⟩|⟨l,_⟩
  · exact (mem_filter.mp l).1
  exact xs l

theorem common_signs (e : Events f A T x y v h) (xs : X ⊆ S)
    (near : ∀ i ∈ T, Belt.dist (region f S (v i) (h i)) X ≤ D)
    (mp : 0 < m) :
    ∃ Z ⊆ S, m^2*Z.card ≤ T.card*D ∧
      ∃ U ⊆ T, T.card ≤ U.card + 12*A.card*m ∧
      ∀ i ∈ U, dev f S X v h i ⊆ Z := by
  obtain ⟨Z,zs,z,rare⟩ := popular (S := S) (F := dev f S X v h) (T := T)
    near (m^2)
  let B := T.filter fun i => ∃ p ∈ S \ Z, p ∈ dev f S X v h i
  have b : B.card ≤ 12*A.card*m := by
    apply Nat.le_of_mul_le_mul_left _ mp
    exact (few_deviations e xs sdiff_subset rare m).trans_eq (by ring)
  refine ⟨Z,zs,z,T \ B,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (show B ⊆ T from filter_subset ..)]
    omega
  intro i a p u
  obtain ⟨j,q⟩ := mem_sdiff.mp a
  by_contra c
  exact q (mem_filter.mpr ⟨j,p,mem_sdiff.mpr ⟨dev_inside f xs v h i u,c⟩,u⟩)

end
end OrchardRoots.Depth

#print axioms OrchardRoots.Depth.popular
#print axioms OrchardRoots.Depth.common_signs
