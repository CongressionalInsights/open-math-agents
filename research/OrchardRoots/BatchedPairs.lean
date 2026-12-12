import ReferenceTimes

/-!
# Pairs from one side of the reference line, with a cost per representative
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


lemma chain_hits (u : Set.InjOn f.speed ↑A) (k : ℕ) :
    ∃ P : Finset (α × α), P.card ≤ 4*A.card*k ∧
      ∀ B ∈ f.sets A, ∀ p q, ((0 < f.speed p ∧ 0 < f.speed q) ∨
        (f.speed p ≤ 0 ∧ f.speed q ≤ 0)) → f.Hit B k p q → Covers P p q := by
  obtain ⟨cp,cn⟩ := f.nested A
  have pos_in (B) (b : B ∈ (f.sets A).image f.pos) : B ⊆ A := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp b
    exact (filter_subset ..).trans (in_sets l)
  have neg_in (B) (b : B ∈ (f.sets A).image f.neg) : B ⊆ A := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp b
    exact (filter_subset ..).trans (in_sets l)
  obtain ⟨U,c,a⟩ := Zone.chain_cover u cp pos_in k
  obtain ⟨V,d,b⟩ := Zone.chain_cover u cn neg_in k
  refine ⟨U ∪ V,(card_union_le ..).trans ((Nat.add_le_add c d).trans_eq (by ring)),?_⟩
  intro B hb p q e h
  have l := h.here (u.mono (coe_subset.mpr (in_sets hb)))
  rcases e with ⟨ip,iq⟩|⟨ip,iq⟩
  · exact (a _ (mem_image_of_mem f.pos hb) p q
      (h.restrict (filter_subset ..) (mem_filter.mpr ⟨l.1,ip⟩)
        (mem_filter.mpr ⟨l.2.1,iq⟩))).weaken subset_union_left
  exact (b _ (mem_image_of_mem f.neg hb) p q
    (h.restrict (filter_subset ..) (mem_filter.mpr ⟨l.1,ip⟩)
      (mem_filter.mpr ⟨l.2.1,iq⟩))).weaken subset_union_right

lemma batched_hits (u : Set.InjOn f.speed ↑A) (I : Finset ℝ) (k : ℕ) :
    ∃ J : Finset (α × α), J.card ≤ 4*A.card*k + I.card*(2*k^2) ∧
      ∀ s ∈ I, ∀ p q, f.Hit (f.act A s) k p q → Covers J p q := by
  obtain ⟨P,n,held⟩ := chain_hits u k
  have mix (s : ℝ) := Zone.cross_cover
    (u.mono (coe_subset.mpr (show f.act A s ⊆ A from filter_subset ..))) k
  choose M count cross using mix
  let X := I.biUnion M
  have e : X.card ≤ I.card*(2*k^2) :=
    (card_biUnion_le_card_mul _ _ (k*(2*k)) fun i _ => count i).trans_eq (by ring)
  refine ⟨P ∪ X,(card_union_le ..).trans (Nat.add_le_add n e),?_⟩
  intro s j p q h
  have incl : M s ⊆ P ∪ X := fun _ z => mem_union_right _ (mem_biUnion.mpr ⟨s,j,z⟩)
  rcases lt_or_ge 0 (f.speed p) with ip|ip <;>
    rcases lt_or_ge 0 (f.speed q) with iq|iq
  · exact (held _ (f.mem_sets A s) p q (Or.inl ⟨ip,iq⟩) h).weaken subset_union_left
  · exact (cross s p q ip iq h).weaken incl
  · exact (cross s q p iq ip h.flip).symm.weaken incl
  exact (held _ (f.mem_sets A s) p q (Or.inr ⟨ip,iq⟩) h).weaken subset_union_left

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.batched_hits
