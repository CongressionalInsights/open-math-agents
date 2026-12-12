import HiddenIntervals
import PinnedDensity

/-!
# The join estimate in the original metric for all pairs from the dense part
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

def scale (C L : ℕ) := 1 + C*(2*(L+1)+8)

lemma lift_pair (g : Good S h) (sub : A ⊆ S) (dp : 0 < d) (ep : p ∈ A) (eq : q ∈ A)
    (n : p ≠ q) (e : (p,q) ∉ escapes A h d L)
    (lo : (p,q) ∉ loss A S h ((L+1)*d) (C*(2*((L+1)*d)+8))) :
    confined S h d (scale C L) p q := by
  intro X _ ps qt
  have f := of_not_not ((escaped ep eq n).not.mp e)
  have b := f (X ∩ A) inter_subset_right (clip_visible sub ep ps) (clip_visible sub eq qt)
  obtain ⟨s,i⟩ := (mem_filter.mp ps).2
  have j : dist (join A h p q) (seen h A p s) ≤ (L+1)*d := by
    rw [add_mul,one_mul]
    exact (triangle _ (X ∩ A) _).trans (Nat.add_le_add (by rw [Belt.flip];exact b)
      ((clip sub).trans i))
  have u := longer g sub ep eq n lo j
  rw [Belt.flip] at u
  refine (triangle _ (seen h S p s) _).trans ((Nat.add_le_add i u).trans ?_)
  rw [scale,add_mul 1,one_mul,mul_assoc C,add_mul (2*(L+1)),mul_assoc 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

def failing (A S : Cell) (h : ℝ) (d L : ℕ) :=
  (A ×ˢ A).filter fun z => z.1 ≠ z.2 ∧ ¬ confined S h d L z.1 z.2

theorem lift_busy (C R : ℕ) (cp : 0 < C) (rp : 0 < R) :
    ∃ L : ℕ, 0 < L ∧ ∀ {S A : Cell} {T : Finset Line} {d : ℕ} {h : ℝ}, 0 < d →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → A ⊆ S →
      (∀ l ∈ T, l ∈ four A) → Busy A T R → C*(failing A S h d L).card ≤ S.card^2 := by
  obtain ⟨L,_,go⟩ := confinement (2*C) R (by positivity) rp
  refine ⟨scale (2*C) L,by unfold scale;positivity,?_⟩
  intro S A T d h dp cap g sub m busy
  have ca : NonCollinearFor 5 (A : Set ℝ²) := cap.subset (coe_subset.mpr sub)
  have ga : Good A h := g.mono (coe_subset.mpr (image_mono chart sub))
  let k := (L+1)*d
  let E := loss A S h k ((2*C)*(2*k+8))
  have i : failing A S h d (scale (2*C) L) ⊆ escapes A h d L ∪ E := by
    rintro ⟨p,q⟩ e
    obtain ⟨a,ne,z⟩ := mem_filter.mp e
    obtain ⟨u,v⟩ := mem_product.mp a
    by_contra! no
    exact z (lift_pair g sub dp u v ne (fun t => no (mem_union_left _ t))
      (fun t => no (mem_union_right _ t)))
  have a := (go dp ca ga m busy).trans (Nat.pow_le_pow_left (card_le_card sub) 2)
  have b : 2*C*E.card ≤ S.card^2 := loss_bound ga ca sub (2*C) k
  refine (Nat.mul_le_mul_left C ((card_le_card i).trans (card_union_le ..))).trans ?_
  rw [mul_add]
  rw [mul_assoc 2] at a b
  omega

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.lift_pair
#print axioms OrchardRoots.Shore.lift_busy
