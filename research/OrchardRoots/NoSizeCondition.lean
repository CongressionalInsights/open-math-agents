import LargeRegions

/-!
# The true join is close to every common observation without a visibility hypothesis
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

open Spacing (join)
variable {T : Finset Line}

/-- No size restriction at the center, which need not be the code of an actual point. -/
def escapes (S : Cell) (h : ℝ) (d L : ℕ) :=
  (S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧
    ∃ X ⊆ S, z.1 ∈ visible S h X d ∧ z.2 ∈ visible S h X d ∧
      L*d < dist X (join S h z.1 z.2)

def confined (S : Cell) (h : ℝ) (d L : ℕ) (p q : ℝ²) :=
  ∀ X ⊆ S, p ∈ visible S h X d → q ∈ visible S h X d →
    dist X (join S h p q) ≤ L*d

lemma escaped (a : p ∈ S) (b : q ∈ S) (ne : p ≠ q) :
    (p,q) ∈ escapes S h d L ↔ ¬ confined S h d L p q := by
  simp only [escapes,mem_filter,mem_product,a,b,true_and,confined]
  push Not
  exact and_iff_right ne

lemma escape_list (S : Cell) (h : ℝ) (d H L : ℕ) :
    escapes S h d L ⊆ Glass.strays S h d H (L*d) ∪ crowd S h (9*d) (H*d) := by
  intro z i
  obtain ⟨e,n,X,sub,l,r,k⟩ := mem_filter.mp i
  rcases le_total (visible S h X (9*d)).card (H*d) with a|a
  · exact mem_union_left _ (mem_filter.mpr ⟨e,n,X,sub,a,l,r,k⟩)
  have v : visible S h X d ⊆ visible S h X (9*d) := by
    intro p j
    obtain ⟨p,t,u⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨p,t,by omega⟩
  exact mem_union_right _ (mem_filter.mpr ⟨e,X,sub,a,v l,v r⟩)

theorem confinement (C R : ℕ) (cp : 0 < C) (rp : 0 < R) :
    ∃ L : ℕ, 0 < L ∧ ∀ {S : Cell} {T : Finset Line} {d : ℕ} {h : ℝ}, 0 < d →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) → Busy S T R →
      C*(escapes S h d L).card ≤ S.card^2 := by
  obtain ⟨H,hp,all⟩ := large_regions (2*C) R (by positivity) rp
  refine ⟨Glass.rangeCost (2*C) H,by unfold Glass.rangeCost;positivity,?_⟩
  intro S T d h dp cap g sub dense
  have a := all dp cap g sub dense
  have b := Glass.strays_bound g cap dp hp (2*C)
  refine (Nat.mul_le_mul_left C ((card_le_card (escape_list S h d H _)).trans
    (card_union_le ..))).trans ?_
  rw [mul_add]
  rw [mul_assoc 2] at a b
  omega

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.escape_list
#print axioms OrchardRoots.Shore.confinement
