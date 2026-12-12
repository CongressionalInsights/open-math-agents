import LostSigns

/-!
# Lifting short intervals of a restricted pencil to the entire point set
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

def gaps (A S : Cell) (h : ℝ) (k m : ℕ) (p : ℝ²) :=
  (A.erase p).filter fun q => m < (caught A S h p q k).card

def loss (A S : Cell) (h : ℝ) (k m : ℕ) :=
  A.biUnion fun p => (gaps A S h k m p).image (Prod.mk p)

lemma loss_size (g : Good A h) (cap : NonCollinearFor 5 (A : Set ℝ²))
    (S : Cell) (k m : ℕ) :
    m*(loss A S h k m).card ≤ A.card * (S.card * (2*k+8)) := by
  refine le_trans (Nat.mul_le_mul_left m card_biUnion_le) ?_
  rw [mul_sum,←smul_eq_mul]
  apply sum_le_card_nsmul
  intro p ep
  let B := gaps A S h k m p
  calc
    _ ≤ m*B.card := Nat.mul_le_mul_left _ card_image_le
    _ = ∑ _ ∈ B, m := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ q ∈ B, (caught A S h p q k).card := sum_le_sum fun _ i => (mem_filter.mp i).2.le
    _ ≤ _ := (sum_le_sum_of_subset (show B ⊆ A.erase p from filter_subset ..)).trans
      (caught_sum g cap ep S k)

lemma loss_bound (g : Good A h) (cap : NonCollinearFor 5 (A : Set ℝ²))
    (sub : A ⊆ S) (C k : ℕ) :
    C*(loss A S h k (C*(2*k+8))).card ≤ S.card^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k+8 by omega)
  rw [←mul_assoc,mul_comm _ C]
  refine (loss_size g cap S k _).trans ?_
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans_eq (by ring)

lemma longer (g : Good S h) (sub : A ⊆ S) (ep : p ∈ A) (eq : q ∈ A) (n : p ≠ q)
    (ok : (p,q) ∉ loss A S h k m) (i : dist (join A h p q) (seen h A p s) ≤ k) :
    dist (join S h p q) (seen h S p s) ≤ m := by
  refine (all_changes g (sub ep) i).trans (le_of_not_gt fun e => ?_)
  exact ok (mem_biUnion.mpr ⟨p,ep,mem_image.mpr
    ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨n.symm,eq⟩,e⟩,rfl⟩⟩)

lemma clip (sub : A ⊆ S) : dist (X ∩ A) (seen h A p s) ≤ dist X (seen h S p s) := by
  rw [Glass.distance,Glass.distance]
  apply card_le_card
  intro z e
  simp only [mem_symmDiff,seen,mem_inter,mem_filter] at e ⊢
  exact e.elim (fun i => .inl ⟨i.1.1,fun l => i.2 ⟨i.1.2,l.2⟩⟩)
    (fun i => .inr ⟨⟨sub i.1.1,i.1.2⟩,fun l => i.2 ⟨l,i.1.1⟩⟩)

lemma clip_visible (sub : A ⊆ S) (ep : p ∈ A) (v : p ∈ visible S h X d) :
    p ∈ visible A h (X ∩ A) d := by
  obtain ⟨t,u⟩ := (mem_filter.mp v).2
  exact mem_filter.mpr ⟨ep,t,(clip sub).trans u⟩

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.loss_size
#print axioms OrchardRoots.Shore.loss_bound
#print axioms OrchardRoots.Shore.longer
#print axioms OrchardRoots.Shore.clip_visible
