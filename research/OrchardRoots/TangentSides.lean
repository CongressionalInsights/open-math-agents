import WireGeodesic

/-!
# Two compatible departures do not meet again on the same side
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
variable {E F : Finset Jump} {e i j : Jump} {A : Finset Cell}

lemma opposite (ep : p ∈ S) (eq : q ∈ S) (agree : p ∈ X ↔ q ∈ X)
    (a : q ∉ Glass.errors S X h p s) (b : p ∉ Glass.errors S X h q t)
    (meet : val h u (chart p) = val h u (chart q)) :
    (s < u ∧ u < t) ∨ (t < u ∧ u < s) := by
  have z := Vista.above_contact eq a
  have v := Vista.above_contact ep b
  rw [propext agree] at v
  let g := Vista.flag (q ∈ X)*(coord h (chart q)-coord h (chart p))
  have d : 0 < g*(s-u) := by
    refine z.trans_eq ?_
    unfold g Sweep.val
    unfold Sweep.val at meet
    linear_combination -(Vista.flag (q ∈ X))*meet
  have e : 0 < g*(u-t) := by
    refine v.trans_eq ?_
    unfold g Sweep.val
    unfold Sweep.val at meet
    linear_combination (Vista.flag (q ∈ X))*meet
  rcases mul_pos_iff.mp d with w|w <;> rcases mul_pos_iff.mp e with y|y
  · exact .inr ⟨sub_pos.mp y.2,sub_pos.mp w.2⟩
  · exact (w.1.not_ge y.1.le).elim
  · exact (y.1.not_ge w.1.le).elim
  exact .inl ⟨sub_neg.mp w.2,sub_neg.mp y.2⟩

lemma overlap_cases {s' t' : ℝ} (a : s < t) (b : s' < t')
    (c : (s < u ∧ u < s') ∨ (s' < u ∧ u < s))
    (e : (t < u ∧ u < t') ∨ (t' < u ∧ u < t)) :
    (t ≤ u ∧ u ≤ s') ∨ (t' ≤ u ∧ u ≤ s) := by
  rcases c with l|l <;> rcases e with r|r
  · exact .inl ⟨r.1.le,l.2.le⟩
  · exact (r.1.not_ge (l.2.trans b).le).elim
  · exact (r.1.not_ge (l.2.trans a).le).elim
  exact .inr ⟨r.1.le,l.2.le⟩

lemma no_two {s' t' : ℝ} (g : Good S h) (ep : p ∈ S) (eq : q ∈ S)
    (far : 100*d < dist X Y)
    (a : dist X (seen h S p s) ≤ 3*d) (b : dist Y (seen h S p t) ≤ 3*d)
    (c : dist X (seen h S q s') ≤ 3*d) (e : dist Y (seen h S q t') ≤ 3*d)
    (m : s < t) (n : s' < t')
    (fx : p ∈ X ↔ q ∈ X) (fy : p ∈ Y ↔ q ∈ Y)
    (l : q ∉ Glass.errors S X h p s) (r : p ∉ Glass.errors S X h q s')
    (k : q ∉ Glass.errors S Y h p t) (i : p ∉ Glass.errors S Y h q t') : p = q := by
  by_contra ne
  have same := Spacing.tie g ep eq ne
  have x := opposite ep eq fx l r same
  have y := opposite ep eq fy k i same
  rcases overlap_cases m n x y with z|z
  · exact not_reversed far a b c e m.le n.le z.1 z.2 same
  exact not_reversed far c e a b n.le m.le z.1 z.2 same.symm

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.opposite
#print axioms OrchardRoots.Shore.no_two
