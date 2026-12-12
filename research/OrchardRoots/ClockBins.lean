import LevelSets

/-!
# Counting occupied clock bins by the times close to them
-/

namespace OrchardRoots.Band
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

open Belt (region dist flip triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}


def epoch (I : Finset ℝ) (s : ℝ) := (I.filter fun x => x < s).card

lemma epoch_monotone (I : Finset ℝ) : Monotone (epoch I) := by
  intro s t h
  exact card_le_card fun x e =>
    mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le h⟩

lemma epoch_lt (a : s ∈ I) (l : s < t) : epoch I s < epoch I t := by
  apply card_lt_card
  refine ⟨fun i e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans l⟩,?_⟩
  exact fun z => lt_irrefl _ (mem_filter.mp (z (mem_filter.mpr ⟨a,l⟩))).2

lemma epoch_inj (I : Finset ℝ) : Set.InjOn (epoch I) ↑I := by
  intro s a t b eq
  rcases lt_trichotomy s t with h|h|h
  · exact ((epoch_lt a h).ne eq).elim
  · exact h
  exact ((epoch_lt b h).ne eq.symm).elim

lemma epochs (I : Finset ℝ) : I.image (epoch I) = range I.card := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro s a
    apply mem_range.mpr
    apply card_lt_card
    exact ⟨filter_subset ..,fun z => lt_irrefl _ (mem_filter.mp (z a)).2⟩
  rw [card_image_of_injOn (epoch_inj I),card_range]

def bin (I : Finset ℝ) (m : ℕ) (t : ℝ) := epoch I t / m

lemma in_bin (p : 0 < m) (i : bin I m s = j) :
    j*m ≤ epoch I s ∧ epoch I s < j*m+m := by
  subst j
  exact ⟨Nat.div_mul_le_self ..,by
    have h := Nat.lt_mul_div_succ (epoch I s) p
    unfold bin
    rw [mul_add,mul_one,mul_comm m] at h
    exact h⟩

lemma cut_interval (I : Finset ℝ) (s t : ℝ) :
    (I.filter fun x => s ≤ x ∧ x ≤ t).card ≤ epoch I t + 1 - epoch I s ∨ t < s := by
  rcases lt_or_ge t s with h|h
  · exact Or.inr h
  left
  rw [←card_image_of_injOn ((epoch_inj I).mono (coe_subset.mpr (filter_subset ..)))]
  refine le_trans (card_le_card ?_) (Nat.card_Ico (a := epoch I s) (b := epoch I t+1)).le
  refine image_subset_iff.mpr ?_
  intro x e
  obtain ⟨_,a,b⟩ := mem_filter.mp e
  exact mem_Ico.mpr ⟨epoch_monotone I a,Nat.lt_succ_of_le (epoch_monotone I b)⟩

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.epochs
#print axioms OrchardRoots.Band.in_bin
#print axioms OrchardRoots.Band.cut_interval
