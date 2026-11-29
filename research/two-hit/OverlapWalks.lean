import Mathlib

/-! Agreement across more than nine shared marks on two successive overlaps
gives an original-edge concentration estimate for irreducible cubic charts. -/
namespace TwoHit
open Finset
open scoped Classical

theorem overlap_walks {X Y K : Type*} [DecidableEq K] (E : Finset (X × Y)) (ne : E.Nonempty)
    (label : X × Y → K) (left right : X × Y → Finset (X × Y))
    (L : ∀ e ∈ E, ∀ f ∈ left e, f ∈ E ∧ f.1 = e.1 ∧ label f = label e)
    (R : ∀ e ∈ E, ∀ g ∈ right e, g ∈ E ∧ g.2 = e.2 ∧ label g = label e) :
    ∃ key ∈ E.image label, (∑ e ∈ E, (left e).card * (right e).card) ≤
      E.card*(E.filter fun f => label f = key).card := by
  classical
  let paths (e : X × Y) := left e ×ˢ right e
  have dis : (E : Set (X × Y)).PairwiseDisjoint paths := by
    intro e he f hf different
    apply disjoint_left.mpr
    intro z hz hfz
    obtain ⟨l,r⟩ := mem_product.mp hz
    obtain ⟨l',r'⟩ := mem_product.mp hfz
    exact different (Prod.ext ((L e he _ l).2.1.symm.trans (L f hf _ l').2.1)
      ((R e he _ r).2.1.symm.trans (R f hf _ r').2.1))
  let withLabel (f : X × Y) := E.filter fun g => label g = label f
  obtain ⟨f,hf,top⟩ := exists_max_image E (fun f => (withLabel f).card) ne
  refine ⟨label f,mem_image_of_mem label hf,?_⟩
  have cover : E.biUnion paths ⊆ E.biUnion (fun g => {g} ×ˢ withLabel g) := by
    intro z hz
    obtain ⟨e,he,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    obtain ⟨he₁,_,hx⟩ := L e he _ hl
    obtain ⟨he₂,_,hy⟩ := R e he _ hr
    exact mem_biUnion.mpr ⟨z.1,he₁,mem_product.mpr
      ⟨mem_singleton_self _,mem_filter.mpr ⟨he₂,hy.trans hx.symm⟩⟩⟩
  calc
    _ = (E.biUnion paths).card := by rw [card_biUnion dis]; simp [paths]
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ g ∈ E, ({g} ×ˢ withLabel g).card := card_biUnion_le
    _ ≤ ∑ _g ∈ E, (withLabel f).card := sum_le_sum (fun g hg => by simpa using top g hg)
    _ = _ := by simp [withLabel]

end TwoHit
#print axioms TwoHit.overlap_walks
