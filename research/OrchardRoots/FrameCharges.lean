import FaceRecords

/-!
# Costs of exclusions between opposite and adjacent edges
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}
variable {u v : ι × ι} {E F : Finset (ι × ι)} {p : Order4} {A : Finset α}

def hits (T : Finset ι) (f : ι → Fin 4 → α) (E : Finset (ι × ι))
    (test : (ι → Fin 4 → α) → Order4 → ι × ι → ι × ι → Prop) (p : Order4) :=
  (T ×ˢ T).filter fun u => Function.Surjective p ∧ ∃ e ∈ E, test f p u e

lemma opposite_cost (g : Unique T f) (p : Order4) (E : Finset (ι × ι)) :
    (hits T f E Records p).card ≤ E.card := by
  have step (u) (i : u ∈ hits T f E Records p) := (mem_filter.mp i).2.2
  choose! e x a using step
  refine card_le_card_of_injOn e x ?_
  intro u i v j eq
  have l := a v j
  rw [←eq] at l
  exact opposite_unique g (mem_filter.mp i).1 (mem_filter.mp j).1
    (mem_filter.mp i).2.1 (a _ i) l

lemma adjacent_cost (g : Unique T f) (b : ∀ r ∈ T, ∀ i, f r i ∈ A)
    (p : Order4) (E : Finset (ι × ι)) :
    (hits T f E Adjacent p).card ≤ E.card*A.card := by
  have step (u) (i : u ∈ hits T f E Adjacent p) := (mem_filter.mp i).2.2
  choose! e x a using step
  rw [←card_product]
  refine card_le_card_of_injOn (fun u => (e u, read f u (p 3))) ?_ ?_
  · intro u i
    obtain ⟨v,w⟩ := mem_product.mp (mem_filter.mp i).1
    apply mem_product.mpr
    refine ⟨x _ i,?_⟩
    unfold read
    split
    · exact b _ v _
    exact b _ w _
  intro u i v j eq
  obtain ⟨h,z⟩ := Prod.mk.inj eq
  have l := a v j
  rw [←h] at l
  exact adjacent_unique g (mem_filter.mp i).1 (mem_filter.mp j).1
    (mem_filter.mp i).2.1 (a _ i) l z

def Safe (T : Finset ι) (f : ι → Fin 4 → α) (E F : Finset (ι × ι)) (u : ι × ι) :=
  ∀ p : Order4, Function.Surjective p → ∀ e ∈ T ×ˢ T,
    (Records f p u e → e ∉ E) ∧ (Adjacent f p u e → e ∉ F)

def kept (T : Finset ι) (f : ι → Fin 4 → α) (E F : Finset (ι × ι)) :=
  (squares T f).filter (Safe T f E F)

def within (T : Finset ι) (E : Finset (ι × ι)) := (T ×ˢ T).filter (· ∈ E)

theorem edits (g : Unique T f) (b : ∀ r ∈ T, ∀ i, f r i ∈ A) (E F : Finset (ι × ι)) :
    (squares T f).card ≤ (kept T f E F).card +
      256*((within T E).card + (within T F).card*A.card) := by
  let H := fun p => hits T f (within T E) Records p ∪ hits T f (within T F) Adjacent p
  have s : squares T f ⊆ kept T f E F ∪ univ.biUnion H := by
    intro u i
    by_cases e : u ∈ univ.biUnion H
    · exact mem_union_right _ e
    refine mem_union_left _ (mem_filter.mpr ⟨i,?_⟩)
    intro p t z k
    have n : z ∈ E → z ∈ within T E := fun w => mem_filter.mpr ⟨k,w⟩
    have m : z ∈ F → z ∈ within T F := fun w => mem_filter.mpr ⟨k,w⟩
    have j : u ∈ T ×ˢ T := (mem_filter.mp i).1
    exact ⟨fun w a => e (mem_biUnion.mpr ⟨p,mem_univ _,mem_union_left _
      (mem_filter.mpr ⟨j,t,z,n a,w⟩)⟩),
      fun w a => e (mem_biUnion.mpr ⟨p,mem_univ _,mem_union_right _
        (mem_filter.mpr ⟨j,t,z,m a,w⟩)⟩)⟩
  refine (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  have n : (univ : Finset Order4).card = 256 := by simp [Order4]
  rw [←n]
  exact card_biUnion_le_card_mul _ _ _ fun _ _ =>
    (card_union_le ..).trans (Nat.add_le_add (opposite_cost g _ _) (adjacent_cost g b _ _))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.opposite_cost
#print axioms OrchardRoots.Frame.adjacent_cost
#print axioms OrchardRoots.Frame.edits
