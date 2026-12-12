import RoofCuts
import PrevCost

/-!
# Sampling the boundary and bounding crowded endpoints
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}

variable {a c e : Ray} {O R : Finset Ray} {f : α → Ray} {x y : β → ℝ}

variable {H L N : ℝ → ℝ} {r σ τ : ℝ}
variable {C I : Finset ℝ} {a₀ b₀ : α → ℝ} {g : ℝ → Ray}

open Band (interval bin interval_size bin_count epoch_monotone)

lemma choose_cuts (I : Finset ℝ) (mp : 0 < m) :
    ∃ C : Finset ℝ, C.card*m ≤ I.card + m ∧
      ∀ s ∈ I, ∀ t ∈ I, bin I m s ≠ bin I m t → Apart C s t := by
  let W := I.image (bin I m)
  have has (i) (e : i ∈ W) : ∃ z ∈ interval I m i, ∀ t ∈ interval I m i, t ≤ z := by
    obtain ⟨s,l,q⟩ := mem_image.mp e
    exact exists_max_image _ id (show (interval I m i).Nonempty from
      ⟨s,mem_filter.mpr ⟨l,q⟩⟩)
  choose! F w k using has
  let C := W.image F
  have c : C.card*m ≤ I.card + m := by
    refine (Nat.mul_le_mul_right _ card_image_le).trans (bin_count (I := I) mp ?_)
    exact fun j e => ⟨_,(mem_filter.mp (w j e)).2,fun _ i _ _ => i⟩
  have b {s t : ℝ} (si : s ∈ I) (l : bin I m s < bin I m t) :
      ∃ u ∈ C, s ≤ u ∧ u < t := by
    have sW : bin I m s ∈ W := mem_image_of_mem _ si
    refine ⟨_,mem_image_of_mem F sW,k _ sW s (mem_filter.mpr ⟨si,rfl⟩),?_⟩
    have low := (mem_filter.mp (w _ sW)).2
    by_contra! h
    apply l.not_ge
    rw [←low]
    exact Nat.div_le_div_right (epoch_monotone I h)
  refine ⟨C,c,?_⟩
  intro s si t ti n
  exact n.lt_or_gt.elim (fun l => .inl (b si l)) (fun l => .inr (b ti l))

def Narrow (A : Finset α) (a : α → ℝ) :=
  ∀ s, (A.filter fun p => a p = s).card ≤ 4

def group (A : Finset α) (I : Finset ℝ) (a : α → ℝ) (m : ℕ) (s : ℝ) :=
  A.filter fun p => bin I m (a p) = bin I m s

lemma group_size (mp : 0 < m) (atI : ∀ p ∈ A, a₀ p ∈ I)
    (few : Narrow A a₀) (s : ℝ) : (group A I a₀ m s).card ≤ 4*m := by
  let U := group A I a₀ m s
  have a : U.image a₀ ⊆ interval I m (bin I m s) := by
    intro t e
    obtain ⟨p,b,rfl⟩ := mem_image.mp e
    obtain ⟨i,h⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨atI _ i,h⟩
  refine (card_le_mul_card_image U (f := a₀) 4 ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card a).trans (interval_size I mp _)))
  intro t _
  exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (few t)

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.choose_cuts
#print axioms OrchardRoots.Roof.group_size
