import ZoneActive

/-!
# Linearly many pairs account for all shallow crossings in all active families
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


theorem pair_cover (u : Set.InjOn f.speed ↑A) (k : ℕ) :
    ∃ P : Finset (α × α), P.card ≤ A.card*(4*k) + (2*A.card+1)*(2*k^2) ∧
      ∀ B ∈ f.sets A, ∀ p q, f.Hit B k p q → Covers P p q := by
  obtain ⟨cp,cn⟩ := f.nested A
  have pos_in (B) (b : B ∈ (f.sets A).image f.pos) : B ⊆ A := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp b
    exact (filter_subset ..).trans (in_sets l)
  have neg_in (B) (b : B ∈ (f.sets A).image f.neg) : B ⊆ A := by
    obtain ⟨L,l,rfl⟩ := mem_image.mp b
    exact (filter_subset ..).trans (in_sets l)
  obtain ⟨U,c,a⟩ := chain_cover u cp pos_in k
  obtain ⟨V,d,b⟩ := chain_cover u cn neg_in k
  have mix (B) (h : B ∈ f.sets A) := cross_cover (u.mono (coe_subset.mpr (in_sets h))) k
  choose! M count cross using mix
  let X := (f.sets A).biUnion M
  have e : X.card ≤ (2*A.card+1)*(k*(2*k)) :=
    (card_biUnion_le_card_mul _ _ _ count).trans (Nat.mul_le_mul_right _ (f.active_count A))
  refine ⟨U ∪ V ∪ X,?_,?_⟩
  · calc
      _ ≤ (U.card + V.card) + X.card :=
        (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) le_rfl)
      _ ≤ (A.card*(2*k) + A.card*(2*k)) + (2*A.card+1)*(k*(2*k)) :=
        Nat.add_le_add (Nat.add_le_add c d) e
      _ = _ := by ring
  intro B hb p q h
  have l := h.here (u.mono (coe_subset.mpr (in_sets hb)))
  have incl : M B ⊆ U ∪ V ∪ X := fun _ z =>
    mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨B,hb,z⟩))
  rcases lt_or_ge 0 (f.speed p) with ip|ip <;>
    rcases lt_or_ge 0 (f.speed q) with iq|iq
  · exact (a _ (mem_image_of_mem f.pos hb) p q
      (h.restrict (filter_subset ..) (mem_filter.mpr ⟨l.1,ip⟩)
        (mem_filter.mpr ⟨l.2.1,iq⟩))).weaken
        (subset_union_left.trans subset_union_left)
  · exact (cross B hb p q ip iq h).weaken incl
  · exact (cross B hb q p iq ip h.flip).symm.weaken incl
  exact (b _ (mem_image_of_mem f.neg hb) p q
    (h.restrict (filter_subset ..) (mem_filter.mpr ⟨l.1,ip⟩)
      (mem_filter.mpr ⟨l.2.1,iq⟩))).weaken
      (subset_union_right.trans subset_union_left)

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.pair_cover
