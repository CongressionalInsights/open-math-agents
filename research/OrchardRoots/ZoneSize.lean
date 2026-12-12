import FirstVertex
import TwoContainers

/-!
# A zone with at most a prescribed number of separating wires has linear complexity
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


theorem zone_bound (u : Set.InjOn f.speed ↑A) (c : Cap f A 4) (D : ℕ) :
    (zone f A D).card ≤ 80000*(A.card+1)*(D+1) := by
  obtain ⟨J,n,held⟩ := near_corners u c D
  have sub : zone f A D ⊆ insert ∅ (insert A (J.biUnion (vertex f A))) := by
    intro X e
    obtain ⟨_,⟨x,rfl⟩,t,l⟩ := mem_filter.mp e
    rw [mem_insert,mem_insert]
    refine or_iff_not_imp_left.mpr fun ne => or_iff_not_imp_left.mpr fun full => ?_
    obtain ⟨p,i,q,j,d,s,eq,z⟩ :=
      at_vertex (t := x 0) (w := x 1) (X := paint f A x) u rfl ne full
    have lo : dist (region f A s (f.value p s)) (f.act A t) ≤ D+4 := by
      rw [flip]
      have a : dist (paint f A x) (region f A s (f.value p s)) ≤ 4 :=
        (card_le_card z).trans (c _ _)
      exact (triangle _ (paint f A x) _).trans (Nat.add_le_add ((flip ..).le.trans l) a)
    rcases held p i q j d s t eq lo with b|b
    · exact mem_biUnion.mpr ⟨_,b,vertex_hit u i j d eq z⟩
    rw [eq] at z
    exact mem_biUnion.mpr ⟨_,b,vertex_hit u j i d.symm eq.symm z⟩
  have cost := (card_biUnion_le_card_mul J (vertex f A) 16
    (fun e _ => count_vertex c e)).trans (Nat.mul_le_mul_right _ n)
  refine (card_le_card sub).trans ((card_insert_le ..).trans
    ((Nat.add_le_add (card_insert_le ..) le_rfl).trans
    ((Nat.add_le_add (Nat.add_le_add cost le_rfl) le_rfl).trans ?_)))
  nlinarith

theorem segment_catalog (u : Set.InjOn f.speed ↑A) (c : Cap f A 4) (k D : ℕ) :
    ∃ 𝓕 : Finset (Finset α), 𝓕.card ≤ 80000*(A.card+1)*(k+D+1) ∧
      (∀ B ∈ 𝓕, B.card ≤ listCap k) ∧
      ∀ {x y : ℝ²} {s : ℝ}, dist (paint f A x) (paint f A y) ≤ k →
        dist (paint f A x) (f.act A s) ≤ D →
        ∃ P ∈ 𝓕, ∃ Q ∈ 𝓕, paint f A x ∆ paint f A y ⊆ P ∪ Q := by
  obtain ⟨𝓕,n,w⟩ := two_sets f A k D
  exact ⟨𝓕,n.trans (zone_bound u c _),w⟩

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.zone_bound
#print axioms OrchardRoots.Belt.segment_catalog
