import RegionRoutes

/-!
# Stopping on the first terminal and charging the two ends of a packed path
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}


lemma Roads.first (p : G.path x y H) (sub : H ⊆ F) (short : H.card ≤ k)
    (a : x ∈ A) (b : y ∈ A) (ne : x ≠ y) :
    ∃ z L, L ⊆ H ∧ Link G F A k ⟨x,z,L⟩ := by
  let Z := (A ×ˢ H.powerset).filter fun h => x ≠ h.1 ∧ G.path x h.1 h.2
  have h : (y,H) ∈ Z := mem_filter.mpr ⟨mem_product.mpr
    ⟨b,mem_powerset.mpr Subset.rfl⟩,ne,p⟩
  obtain ⟨⟨z,L⟩,e,best⟩ := exists_min_image Z (fun i => i.2.card) ⟨_,h⟩
  obtain ⟨r,d,w⟩ := mem_filter.mp e
  obtain ⟨c,t⟩ := mem_product.mp r
  have use : L ⊆ H := mem_powerset.mp t
  refine ⟨z,L,use,w,use.trans sub,(card_le_card use).trans short,a,c,d,?_⟩
  intro u eu j
  change u ∈ ({x,z} : Finset α)
  rw [mem_insert,mem_singleton]
  by_contra! no
  obtain ⟨B,bs,out,q⟩ := G.cut w eu no.2
  have s : (u,B) ∈ Z := mem_filter.mpr ⟨mem_product.mpr
    ⟨j,mem_powerset.mpr (bs.trans use)⟩,no.1.symm,q⟩
  have y : z ∈ L := G.finish w
  exact out ((eq_of_subset_of_card_le bs (best _ s)).symm ▸ y)

def neighbors (P : Finset (Arc α)) (x : α) :=
  (P.filter fun p => x ∈ p.pair).biUnion Arc.pair

lemma neighbor_mem (e : p ∈ P) (a : x ∈ p.pair) (b : y ∈ p.pair) : y ∈ neighbors P x :=
  mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨e,a⟩,b⟩

lemma pair_card (p : Arc α) : p.pair.card ≤ 2 :=
  (card_insert_le ..).trans (by simp)

lemma neighbor_cost (P : Finset (Arc α)) (A : Finset α) :
    ∑ x ∈ A, (neighbors P x).card ≤ P.card*4 := by
  have w (x) (_ : x ∈ A) : (neighbors P x).card ≤
      (P.filter fun p => x ∈ p.pair).card*2 :=
    card_biUnion_le_card_mul _ _ _ (fun p _ => pair_card p)
  have swap : ∑ x ∈ A, (P.filter fun p => x ∈ p.pair).card =
      ∑ p ∈ P, (A.filter fun x => x ∈ p.pair).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x (p : Arc α) => x ∈ p.pair)
  refine (sum_le_sum w).trans ?_
  rw [←sum_mul,swap]
  have l (p) (_ : p ∈ P) : (A.filter fun x => x ∈ p.pair).card ≤ 2 :=
    (card_le_card (show _ ⊆ p.pair from fun _ h => (mem_filter.mp h).2)).trans (pair_card p)
  exact (Nat.mul_le_mul_right _ (sum_le_sum l)).trans_eq (by
    rw [sum_const,smul_eq_mul]; ring)

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.Roads.first
#print axioms OrchardRoots.Reach.neighbor_cost
