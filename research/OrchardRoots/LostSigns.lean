import NoSizeCondition

/-!
# Charging each sign lost on a restriction to a true crossing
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

lemma foot_inside (g : Good S h) (ep : p ∈ S)
    (i : a ∈ seen h S p s) (j : a ∉ seen h S p t) :
    Glass.bounds s (time h p a) t := by
  obtain ⟨ea,l⟩ := mem_filter.mp i
  have n : p ≠ a := fun v => (by rw [v] at l;exact lt_irrefl _ l)
  have r := le_of_not_gt fun v => j (mem_filter.mpr ⟨ea,v⟩)
  rcases r.eq_or_lt with v|v
  · rw [Zone.unique_time g ep ea n (tie g ep ea n) v.symm]
    exact (le_total s t).elim (fun e => .inl ⟨e,le_rfl⟩) (fun e => .inr ⟨le_rfl,e⟩)
  apply Glass.foot_time g ep ea n
  rw [relative_value,relative_value,one_mul,one_mul]
  exact .inl ⟨sub_neg.mpr l,sub_pos.mpr v⟩

def caught (A S : Cell) (h : ℝ) (p q : ℝ²) (k : ℕ) :=
  S.filter fun a => dist (join A h p q) (join A h p a) ≤ k

lemma all_changes (g : Good S h) (ep : p ∈ S)
    (i : dist (join A h p q) (seen h A p s) ≤ k) :
    dist (join S h p q) (seen h S p s) ≤ (caught A S h p q k).card := by
  rw [Glass.distance]
  apply card_le_card
  intro a j
  rcases mem_symmDiff.mp j with ⟨l,r⟩|⟨l,r⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp l).1,
      (Glass.sweep_dist A h p (foot_inside g ep l r)).trans i⟩
  exact mem_filter.mpr ⟨(mem_filter.mp l).1,
    (Glass.sweep_dist A h p (foot_inside g ep l r).flip).trans i⟩

lemma caught_sum (g : Good A h) (cap : NonCollinearFor 5 (A : Set ℝ²)) (ep : p ∈ A)
    (S : Cell) (k : ℕ) :
    ∑ q ∈ A.erase p, (caught A S h p q k).card ≤ S.card * (2*k+8) := by
  simp only [caught,card_filter]
  rw [sum_comm]
  refine sum_le_card_nsmul _ _ _ (fun a _ => ?_) |>.trans_eq (smul_eq_mul ..)
  rw [←card_filter]
  refine le_trans (card_le_card ?_) (rays_size g cap ep (join A h p a) k)
  intro q i
  obtain ⟨e,l⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨(mem_erase.mp e).2,(mem_erase.mp e).1.symm,l⟩

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.foot_inside
#print axioms OrchardRoots.Shore.all_changes
#print axioms OrchardRoots.Shore.caught_sum
