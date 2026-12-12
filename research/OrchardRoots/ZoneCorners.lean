import PairCases

/-!
# Counting all near-reference vertices with one batch of sign tests
-/

namespace OrchardRoots.Belt
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}


theorem corners (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (I : Finset ℝ) (k : ℕ) :
    ∃ J : Finset (α × α), J.card ≤ 8*A.card*k + 16*I.card*k^2 ∧
      ∀ t ∈ I, ∀ p q s, Corner f A (f.act A t) k p q s → Covers J p q := by
  obtain ⟨P,np,pall⟩ := batched_hits u I k
  obtain ⟨Q,nq,qall⟩ := batched_hits (inversion_inj u) I k
  let V := fun t => equal_pairs f A t k ∪ opposites f A (f.act A t) k
  let Y := I.biUnion V
  have one (t) (_ : t ∈ I) : (V t).card ≤ 12*k^2 := by
    refine (card_union_le ..).trans ((Nat.add_le_add (equal_pairs_bound u c t k)
      (opposites_bound ..)).trans ?_)
    nlinarith [Nat.le_self_pow (show 2 ≠ 0 from by decide) k]
  have ny := card_biUnion_le_card_mul I V _ one
  refine ⟨P ∪ Q ∪ Y,?_,?_⟩
  · refine (card_union_le ..).trans ((Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add np nq)) ny).trans_eq ?_)
    ring
  intro t i p q s e
  have v : V t ⊆ P ∪ Q ∪ Y := fun _ j => mem_union_right _ (mem_biUnion.mpr ⟨t,i,j⟩)
  by_cases a : p ∈ f.act A t
  · by_cases b : q ∈ f.act A t
    · exact (pall t i p q (e.pos a b)).weaken (subset_union_left.trans subset_union_left)
    exact Or.inl (v (mem_union_right _ (e.straddles u a b)))
  by_cases b : q ∈ f.act A t
  · exact Or.inr (v (mem_union_right _ (e.flip.straddles u b a)))
  rcases e.bottom a b with d|d
  · exact d.weaken (subset_union_left.trans v)
  exact (qall t i p q d).weaken (subset_union_right.trans subset_union_left)

theorem near_corners (u : Set.InjOn f.speed ↑A) (c : Cap f A 4) (D : ℕ) :
    ∃ J : Finset (α × α), J.card ≤ 5000*A.card*(D+1) ∧
      ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ s t, f.value p s = f.value q s →
        dist (region f A s (f.value p s)) (f.act A t) ≤ D+4 → Covers J p q := by
  let d := D+1
  have pd : 0 < d := Nat.succ_pos _
  by_cases large : A.card ≤ d
  · refine ⟨A ×ˢ A,?_,fun p i q j _ _ _ _ _ => Or.inl (mem_product.mpr ⟨i,j⟩)⟩
    rw [card_product]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) large
  obtain ⟨I,ni,hit⟩ := representatives f A pd
  have small : I.card*d ≤ 3*A.card := by omega
  let k := D+4+d+4
  obtain ⟨P,sz,holds⟩ := corners u c I k
  refine ⟨P,sz.trans ?_,?_⟩
  · have b : k ≤ 10*d := by unfold k d;omega
    calc
      _ ≤ 8*A.card*(10*d)+16*I.card*(10*d)^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))
      _ = 80*A.card*d + 1600*(I.card*d)*d := by ring
      _ ≤ 80*A.card*d + 1600*(3*A.card)*d :=
        Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small))
      _ = 4880*A.card*d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4880 ≤ 5000))
  intro p i q j n s t eq le
  obtain ⟨r,er,b⟩ := hit t
  exact holds r er p q s (corner_of_near c i j n eq
    ((triangle _ (f.act A t) _).trans (Nat.add_le_add le b)))

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.corners
#print axioms OrchardRoots.Belt.near_corners
