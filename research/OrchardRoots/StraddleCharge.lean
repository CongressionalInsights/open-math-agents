import CrossSection

/-!
# Opposite-side crossings in one speed order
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


lemma double_star (F : Finset (α × α))
    (w : ∀ U ⊆ F, U.Nonempty → ∃ a ∈ U, ∃ P Q : Finset α, P.card ≤ k ∧ Q.card ≤ k ∧
      ∀ b ∈ U, (b.1 ∈ P ∨ b.2 ∈ Q) ∧ (b.1 = a.1 → b.2 ∈ Q) ∧
        (b.2 = a.2 → b.1 ∈ P)) : F.card ≤ 2*k^2 := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  let left := fun x => F.filter fun i => i.1 = x
  let right := fun y => F.filter fun i => i.2 = y
  have one (x : α) : (left x).card ≤ k := by
    rcases (left x).eq_empty_or_nonempty with a|a
    · simp [a]
    obtain ⟨b,eb,P,Q,_,n,i⟩ := w (left x) (filter_subset ..) a
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) n
    · exact fun _ e => (i _ e).2.1 ((mem_filter.mp e).2.trans (mem_filter.mp eb).2.symm)
    exact fun _ e _ j u => Prod.ext ((mem_filter.mp e).2.trans (mem_filter.mp j).2.symm) u
  have two (y : α) : (right y).card ≤ k := by
    rcases (right y).eq_empty_or_nonempty with a|a
    · simp [a]
    obtain ⟨b,eb,P,Q,n,_,i⟩ := w (right y) (filter_subset ..) a
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) n
    · exact fun _ e => (i _ e).2.2 ((mem_filter.mp e).2.trans (mem_filter.mp eb).2.symm)
    exact fun _ e _ j u => Prod.ext u ((mem_filter.mp e).2.trans (mem_filter.mp j).2.symm)
  obtain ⟨_,_,P,Q,np,nq,i⟩ := w F Subset.rfl h
  have sub : F ⊆ P.biUnion left ∪ Q.biUnion right := by
    intro b e
    rcases (i _ e).1 with j|j
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,j,mem_filter.mpr ⟨e,rfl⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,j,mem_filter.mpr ⟨e,rfl⟩⟩)
  have n := (card_biUnion_le_card_mul P left k fun i _ => one i).trans (Nat.mul_le_mul_right k np)
  have m := (card_biUnion_le_card_mul Q right k fun i _ => two i).trans (Nat.mul_le_mul_right k nq)
  exact (card_le_card sub).trans ((card_union_le ..).trans ((Nat.add_le_add n m).trans_eq (by ring)))

def across (f : Wires α) (A B : Finset α) (k : ℕ) (p q : α) :=
  p ∈ B ∧ q ∉ B ∧ Corner f A B k p q (f.meet p q)

lemma ordered_cost (i : ∀ b ∈ J, across f A B k b.1 b.2)
    (best : ∀ U ⊆ J, U.Nonempty → ∃ a ∈ U,
      ∀ b ∈ U, f.value b.1 (f.meet a.1 a.2) ≤ f.value b.2 (f.meet a.1 a.2)) :
    J.card ≤ 2*k^2 := by
  apply double_star
  intro U sub e
  obtain ⟨a,m,all⟩ := best _ sub e
  have v := (i _ (sub m)).2.2
  refine ⟨a,m,_,_,v.low,v.high,?_⟩
  intro b eb
  obtain ⟨l,r,cr⟩ := i _ (sub eb)
  have j := all b eb
  have hi := mem_sdiff.mpr (show b.2 ∈ A ∧ b.2 ∉ B from ⟨cr.right,r⟩)
  constructor
  · rcases le_total (f.value b.1 (f.meet a.1 a.2)) (f.value a.1 (f.meet a.1 a.2)) with u|u
    · exact Or.inl (mem_filter.mpr ⟨l,u⟩)
    exact Or.inr (mem_filter.mpr ⟨hi,u.trans j⟩)
  constructor
  · intro c
    rw [c] at j
    exact mem_filter.mpr ⟨hi,j⟩
  intro c
  rw [c,←v.equal] at j
  exact mem_filter.mpr ⟨l,j⟩

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.double_star
#print axioms OrchardRoots.Belt.ordered_cost
