import Sight

/-!
# All changed coordinates can be seen at the same scale
-/

namespace OrchardRoots.Flow
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}
variable {P G F : Finset (Line × Line)} {w : Line × Line} {J : ℕ}

open Broad (along along_paint)
open Zone (Wires)
open Belt (paint region spot)
variable {b c u₀ : ℝ²}

lemma cross (f : Wires ℝ²) (p : ℝ²)
    (l : b 1 < f.value p (b 0)) (r : f.value p (c 0) ≤ c 1) :
    ∃ u ∈ segment ℝ b c, f.value p (u 0) = u 1 := by
  let L := f.value p (b 0) - b 1
  let R := c 1 - f.value p (c 0)
  have lp : 0 < L := sub_pos.mpr l
  have rp : 0 ≤ R := sub_nonneg.mpr r
  have sum : 0 < L+R := add_pos_of_pos_of_nonneg lp rp
  let w := R/(L+R)
  let z := L/(L+R)
  have h : w+z = 1 := by
    unfold w z
    rw [←add_div,add_comm R,div_self sum.ne']
  have eq : w*L = z*R := by unfold w z;ring
  refine ⟨_,⟨w,z,div_nonneg rp sum.le,div_nonneg lp.le sum.le,h,rfl⟩,?_⟩
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  unfold L R Wires.value at eq
  unfold Wires.value
  linear_combination eq - f.offset p*h

lemma changepoint (f : Wires ℝ²) (e : a ∈ paint f S b ∆ paint f S c) :
    ∃ u ∈ segment ℝ b c, f.value a (u 0) = u 1 := by
  rcases mem_symmDiff.mp e with ⟨p,q⟩|⟨p,q⟩
  · obtain ⟨i,w⟩ := Belt.paint_mem.mp p
    exact cross f a w (le_of_not_gt fun k => q (Belt.paint_mem.mpr ⟨i,k⟩))
  obtain ⟨i,w⟩ := Belt.paint_mem.mp p
  rw [segment_symm]
  exact cross f a w (le_of_not_gt fun k => q (Belt.paint_mem.mpr ⟨i,k⟩))

def visible (S : Finset ℝ²) (h : ℝ) (X : Finset ℝ²) (d : ℕ) :=
  S.filter fun p => ∃ t, Belt.dist X (seen h S p t) ≤ d

lemma reached (le : Belt.dist (paint (relative h 1 0) S b) (paint (relative h 1 0) S c) ≤ d)
    (e : a ∈ paint (relative h 1 0) S b ∆ paint (relative h 1 0) S c) :
    a ∈ visible S h (paint (relative h 1 0) S b) d := by
  let f := relative h 1 0
  have i : a ∈ S := by
    rcases mem_symmDiff.mp e with ⟨l,_⟩|⟨l,_⟩ <;> exact (Belt.paint_mem.mp l).1
  obtain ⟨u,z,g⟩ := changepoint f e
  have same : paint f S u = seen h S a (u 0) := by
    rw [←along_paint h 0]
    change Belt.region f S (u 0) (u 1) = _
    rw [←g]
    rfl
  refine mem_filter.mpr ⟨i,u 0,?_⟩
  rw [←same,Belt.flip]
  unfold Belt.dist at le ⊢
  exact (card_le_card (Belt.between z)).trans le

lemma visibility (le : Belt.dist (seen h S a s) (seen h S q t) ≤ d) :
    seen h S a s ∆ seen h S q t ⊆ visible S h (seen h S a s) d := by
  rw [←along_paint h 0 S a s,←along_paint h 0 S q t] at le ⊢
  exact fun _ e => reached le e

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.cross
#print axioms OrchardRoots.Flow.changepoint
#print axioms OrchardRoots.Flow.visibility
