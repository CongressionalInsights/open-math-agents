import OppositeMarks

/-!
# Greedy coloring of interval families in several pencils
-/

namespace OrchardRoots.Cuts
open Finset
open scoped Classical
noncomputable section


variable {α β : Type*} {I : Finset α} {L R : α → ℝ} {π : α → β} {H : ℕ}

def overlap (I : Finset α) (π : α → β) (L R : α → ℝ) (a : α) :=
  I.filter fun j => π j = π a ∧ L j ≤ L a ∧ L a ≤ R j

def Clash (π : α → β) (L R : α → ℝ) (j a : α) :=
  π j = π a ∧ L j ≤ R a ∧ L a ≤ R j

lemma Clash.symm {a j : α} (e : Clash π L R j a) : Clash π L R a j :=
  ⟨e.1.symm,e.2.2,e.2.1⟩

/-- The number of colors is bounded by the depth at the left endpoints.
No bound on the number of intervals or pencils is needed. -/
lemma pencil_colors (valid : ∀ a ∈ I, L a ≤ R a)
    (depth : ∀ a ∈ I, (overlap I π L R a).card ≤ H) :
    ∃ f : α → ℕ, (∀ a ∈ I, f a < H) ∧
      ∀ a ∈ I, ∀ j ∈ I, Clash π L R j a → f j = f a → j = a := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases ne : I.Nonempty
    case neg => exact ⟨fun _ => 0,fun _ h => (ne ⟨_,h⟩).elim,fun _ h => (ne ⟨_,h⟩).elim⟩
    obtain ⟨a,ha,hi⟩ := exists_max_image I L ne
    have sub := erase_subset a I
    obtain ⟨f,ok,sep⟩ := ih _ (erase_ssubset ha) (fun j h => valid j (sub h))
      (fun j h => (card_le_card (filter_subset_filter _ sub)).trans (depth j (sub h)))
    have self : a ∈ overlap I π L R a := mem_filter.mpr ⟨ha,rfl,le_rfl,valid _ ha⟩
    have low : (((overlap I π L R a).erase a).image f).card < (range H).card := by
      rw [card_range]
      exact card_image_le.trans_lt ((card_lt_card (erase_ssubset self)).trans_le (depth a ha))
    obtain ⟨k,small,free⟩ := exists_mem_notMem_of_card_lt_card low
    let g (j : α) := if j = a then k else f j
    have good (j : α) (hj : j ∈ I) (c : Clash π L R j a) (eq : g j = g a) : j = a := by
      by_contra bad
      apply free
      refine mem_image.mpr ⟨j,mem_erase.mpr ⟨bad,mem_filter.mpr ⟨hj,c.1,hi j hj,c.2.2⟩⟩,?_⟩
      simpa only [g,if_neg bad,if_pos rfl] using eq
    refine ⟨g,?_,?_⟩
    · intro j hj
      by_cases e : j = a
      · simpa only [g,if_pos e] using mem_range.mp small
      · simpa only [g,if_neg e] using ok _ (mem_erase.mpr ⟨e,hj⟩)
    intro i ei j ej c eq
    by_cases e : i = a
    · subst i; exact good _ ej c eq
    by_cases d : j = a
    · subst j; exact (good _ ei c.symm eq.symm).symm
    apply sep _ (mem_erase.mpr ⟨e,ei⟩) _ (mem_erase.mpr ⟨d,ej⟩) c
    simpa only [g,if_neg e,if_neg d] using eq

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.pencil_colors
