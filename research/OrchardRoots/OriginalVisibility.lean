import LiftedPairs

/-!
# All six joins on an original four-point line are uniformly confined
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Good relative relative_value)
open Belt (dist triangle paint spot)
open Broad (along along_paint seen)
open OrchardRoots.Flow (visible)
open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
variable {V : Finset Cell} {S X Y Z W : Cell} {p q a z : ℝ²}
  {h s t u v w : ℝ} {d k m n r : ℕ} {B : Cell → Set ℝ²}
  {f : Cell → ℝ² → ℝ}
open Track (Busy)
variable {M N L C H R : ℕ}
open Spacing (join time tie rays rays_size)
variable {T U : Finset Line} {A I : Cell} {K : ℕ}

def escapedLines (S : Cell) (T : Finset Line) (h : ℝ) (d L : ℕ) :=
  T.filter fun l => ∃ p ∈ S, p ∈ l ∧ ∃ q ∈ S, q ∈ l ∧ p ≠ q ∧ ¬ confined S h d L p q

lemma mark_charge (bs : Track.supports S A U) (sub : ∀ l ∈ U, l ∈ four S)
    (ut : U ⊆ T) (h : ℝ) (d L : ℕ) :
    (escapedLines S T h d L).card ≤ T.card - U.card + (failing A S h d L).card := by
  let toLine := fun e : ℝ² × ℝ² => line[ℝ,e.1,e.2]
  have cov : escapedLines S T h d L ⊆ (T \ U) ∪ (failing A S h d L).image toLine := by
    intro l i
    obtain ⟨e,p,ep,a,q,eq,b,n,k⟩ := mem_filter.mp i
    by_cases m : l ∈ U
    · have y := (bs l m).2
      exact mem_union_right _ (mem_image.mpr ⟨(p,q),
        mem_filter.mpr ⟨mem_product.mpr ⟨y p ep a,y q eq b⟩,n,k⟩,line_through (sub _ m) a b n⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨e,m⟩)
  refine (card_le_card cov).trans ((card_union_le ..).trans ?_)
  rw [card_sdiff_of_subset ut]
  exact Nat.add_le_add_left card_image_le _

/-- The center is an arbitrary subset of the original sample. Its size, its
realizability and the number of marks visible there are left unrestricted. -/
theorem original_visibility (C : ℕ) (cp : 0 < C) :
    ∃ L : ℕ, 0 < L ∧ ∀ {S : Cell} {T : Finset Line} {d : ℕ} {h : ℝ}, 0 < d →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
      C*(escapedLines S T h d L).card ≤ S.card^2 := by
  obtain ⟨L,lp,w⟩ := lift_busy (2*C) (2*C) (by positivity) (by positivity)
  refine ⟨L,lp,?_⟩
  intro S T d h dp cap g sub
  obtain ⟨U,ut,A,i,m,busy,a,_⟩ := Track.dense_restriction sub (2*C)
  have b := w dp cap g i (fun l j => (m l j).1) busy
  have z := mark_charge m (fun _ j => sub _ (ut j)) ut h d L
  refine (Nat.mul_le_mul_left C z).trans ?_
  rw [mul_add,Nat.mul_sub]
  simp only [mul_assoc 2] at a b
  omega

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.mark_charge
#print axioms OrchardRoots.Shore.original_visibility
