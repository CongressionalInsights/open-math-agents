import Mathlib

/-!
Keep every surviving record identified by its original ID. The key is a pivot
and a pair of block indices, the position is the pair of positions in those
blocks. No distinct IDs may use the same key and position. A pattern below is
the full set of positions at a key.
-/
namespace OrchardRoots
open Finset
open scoped Classical

theorem common_positions {I K P : Type*} [DecidableEq K] [DecidableEq P]
    (ids : Finset I) (key : I → K) (pos : I → P) (slots : Finset P)
    (hs : ∀ i ∈ ids, pos i ∈ slots)
    (hu : ∀ i ∈ ids, ∀ j ∈ ids, key i = key j → pos i = pos j → i = j)
    (m b : ℕ)
    (size : (ids.image key).card * m + 2^slots.card * b * slots.card < ids.card) :
    ∃ cells ⊆ ids.image key, b < cells.card ∧ ∃ pattern ⊆ slots, m < pattern.card ∧
      ∀ c ∈ cells, ∀ p ∈ pattern, ∃! i, i ∈ ids ∧ key i = c ∧ pos i = p := by
  let keys := ids.image key
  let fiber (c : K) := ids.filter (fun i => key i = c)
  let pat (c : K) := (fiber c).image pos
  let rich := keys.filter (fun c => m < (pat c).card)
  have count (c : K) : (pat c).card = (fiber c).card := by
    apply card_image_of_injOn
    intro i hi j hj h
    obtain ⟨hi',ei⟩ := mem_filter.mp hi
    obtain ⟨hj',ej⟩ := mem_filter.mp hj
    exact hu i hi' j hj' (ei.trans ej.symm) h
  have hsub (c : K) : pat c ⊆ slots := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hs i (mem_filter.mp hi).1
  have mass : ids.card ≤ keys.card * m + rich.card * slots.card := by
    have hmap : Set.MapsTo key (ids : Set I) (keys : Set K) :=
      fun i hi => mem_image_of_mem key hi
    calc
      _ = ∑ c ∈ keys, (fiber c).card := card_eq_sum_card_fiberwise hmap
      _ = (∑ c ∈ keys \ rich, (fiber c).card) + ∑ c ∈ rich, (fiber c).card :=
        (sum_sdiff (show rich ⊆ keys from filter_subset ..)).symm
      _ ≤ (∑ _ ∈ keys \ rich, m) + ∑ _ ∈ rich, slots.card := by
        refine Nat.add_le_add (sum_le_sum fun c hc => ?_) (sum_le_sum fun c _ => ?_)
        · rw [← count]
          obtain ⟨hin,hout⟩ := mem_sdiff.mp hc
          exact le_of_not_gt (fun h => hout (mem_filter.mpr ⟨hin,h⟩))
        · rw [← count]
          exact card_le_card (hsub c)
      _ ≤ keys.card * m + rich.card * slots.card := by
        simp only [sum_const, smul_eq_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card sdiff_subset)) _
  have enough : slots.powerset.card * b < rich.card := by
    rw [card_powerset]
    by_contra! h
    exact (not_lt_of_ge (mass.trans (Nat.add_le_add_left (Nat.mul_le_mul_right slots.card h)
      (keys.card * m)))) size
  obtain ⟨t,ht,hbig⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun c (_ : c ∈ rich) => mem_powerset.mpr (hsub c)) enough
  obtain ⟨c₀,hc₀⟩ := card_pos.mp (Nat.zero_lt_of_lt hbig)
  obtain ⟨h₀,eq⟩ := mem_filter.mp hc₀
  refine ⟨rich.filter (fun c => pat c = t), (filter_subset ..).trans (filter_subset ..),
    hbig,t,mem_powerset.mp ht,eq ▸ (mem_filter.mp h₀).2,?_⟩
  intro c hc p hp
  have e : pat c = t := (mem_filter.mp hc).2
  obtain ⟨i,hi,hip⟩ := mem_image.mp (show p ∈ pat c from e.symm ▸ hp)
  obtain ⟨a,b'⟩ := mem_filter.mp hi
  exact ⟨i,⟨a,b',hip⟩,fun j h => hu j h.1 i a (h.2.1.trans b'.symm) (h.2.2.trans hip.symm)⟩

#print axioms common_positions
end OrchardRoots
