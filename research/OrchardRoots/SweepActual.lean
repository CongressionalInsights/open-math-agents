import SweepMany
import SweepErdos

/-!
# Simultaneous localization on the original four-point lines and marks
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry

variable {S : Finset ℝ²} {T : Finset Line} {C m R h : ℕ} {M : Finset ℕ} {L : Line}

def Actual (S : Finset ℝ²) (T : Finset Line) (R m : ℕ) (L : Line) :=
  ∃ U ⊆ T, L ∈ U ∧ m^2 ≤ R*U.card ∧ ∃ B ⊆ S, B.card ≤ 13*m ∧
    (∀ l ∈ U, l ∈ four B ∧ ∀ p ∈ S, p ∈ l → p ∈ B) ∧
    ∀ p ∈ B, m ≤ R*(U.filter fun l => p ∈ l).card

lemma on_sample (sub : ∀ l ∈ T, l ∈ four S)
    (good : patch (S.image chart) T (marks S) 4 m R L) : Actual S T R m L := by
  obtain ⟨U,u,root,large,rich,B,_,sz,inB⟩ := good
  let D := S.filter fun p => ∃ l ∈ U, p ∈ l
  have keep (l : Line) (hl : l ∈ U) (p : ℝ²) (hp : p ∈ S) (member : p ∈ l) : p ∈ D :=
    mem_filter.mpr ⟨hp,l,hl,member⟩
  refine ⟨U,u,root,large,D,filter_subset ..,?_,fun l hl => ⟨mem_after_restriction
    (filter_subset ..) (sub l (u hl)) (keep l hl),keep l hl⟩,?_⟩
  · rw [← card_image_of_injective _ chart.injective]
    refine (card_le_card (t := B) ?_).trans sz
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨j,l,hl,b⟩ := mem_filter.mp hp
    exact inB l hl ((mark_mem j).mpr b)
  intro p hp
  obtain ⟨j,l,hl,b⟩ := mem_filter.mp hp
  have count := rich l hl _ ((mark_mem j).mpr b)
  unfold degree at count
  simpa only [mark_mem j] using count

/-- The proportion lost on either axis is at most 1/h for h positive.
All four points of every retained line belong to the original sample. -/
theorem same_lines (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : ∀ l ∈ T, l ∈ four S)
    (cp : 0 < C) (mass : S.card^2 ≤ C*T.card) (h : ℕ)
    (ne : M.Nonempty) (ok : ∀ m ∈ M, 0 < m ∧ m ≤ S.card) :
    ∃ U ⊆ T, h*(T.card-U.card) ≤ T.card ∧ ∀ l ∈ U,
      h*(M.filter fun m => ¬Actual S T (70*C*h^2) m l).card ≤ M.card := by
  have d : (S.image chart).card^2 ≤ C*T.card := by
    rwa [card_image_of_injective _ chart.injective]
  obtain ⟨U,u,size,all⟩ := many_scales
    (fun m hm => four_cover cap (ok m hm).1 (ok m hm).2 sub) cp h d ne
  refine ⟨U,u,size,fun l hl => ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (all l hl)
  intro m hm
  obtain ⟨j,no⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨j,fun g => no (on_sample sub g)⟩

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.same_lines
