import RegionPaths

/-!
# A family of small sets accounting for all crossings of any short segment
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


def listCap (k : ℕ) := (Reach.cap (2^k) + 1)^(2^k) * k

/-- Both sets in this conclusion may be chosen from a single family as small
as the number of regions in a slightly enlarged zone. -/
theorem two_sets (f : Wires α) (A : Finset α) (k D : ℕ) :
    ∃ 𝓕 : Finset (Finset α), 𝓕.card ≤ (zone f A (k+D)).card ∧
      (∀ B ∈ 𝓕, B.card ≤ listCap k) ∧
      ∀ {x y : ℝ²} {s : ℝ}, dist (paint f A x) (paint f A y) ≤ k →
        dist (paint f A x) (f.act A s) ≤ D →
        ∃ P ∈ 𝓕, ∃ Q ∈ 𝓕, paint f A x ∆ paint f A y ⊆ P ∪ Q := by
  let V := zone f A (k+D)
  have live (X) (e : X ∈ V) := (mem_filter.mp e).2.1
  obtain ⟨W,n,hit⟩ := Reach.regional_lists (convex f A) live (2^k)
  let U := fun X => (W X).filter fun Z => dist Z X ≤ k
  let M := fun X => (U X).biUnion fun Z => Z ∆ X
  refine ⟨V.image M,card_image_le,?_,?_⟩
  · intro B b
    obtain ⟨X,e,rfl⟩ := mem_image.mp b
    have sz : (U X).card ≤ (Reach.cap (2^k)+1)^(2^k) := (card_filter_le ..).trans (n _ e)
    exact (card_biUnion_le_card_mul _ _ k
      (fun _ e => (mem_filter.mp e).2)).trans (Nat.mul_le_mul_right k sz)
  intro x y s a b
  obtain ⟨H,sub,sz,w⟩ := trace_set a b
  obtain ⟨Z,m,i,j⟩ := hit sub sz w
  have l := sub ((w _).mpr ⟨x,left_mem_segment ..,rfl⟩)
  have r := sub ((w _).mpr ⟨y,right_mem_segment ..,rfl⟩)
  obtain ⟨u,g,rfl⟩ := (w _).mp m
  have lo : dist (paint f A u) (paint f A x) ≤ k := (card_le_card (between g)).trans a
  have hi : dist (paint f A u) (paint f A y) ≤ k :=
    (card_le_card (between (show u ∈ segment ℝ y x from segment_symm ℝ x y ▸ g))).trans
      ((flip ..).le.trans a)
  refine ⟨_,mem_image_of_mem M l,_,mem_image_of_mem M r,?_⟩
  intro p e
  have t : p ∈ (paint f A x ∆ paint f A u) ∪ (paint f A u ∆ paint f A y) :=
    (show paint f A x ∆ paint f A y ⊆ _ from symmDiff_triangle _ (paint f A u) _) e
  rcases mem_union.mp t with d|d
  · rw [symmDiff_comm] at d
    exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨i,lo⟩,d⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨j,hi⟩,d⟩)

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.two_sets
