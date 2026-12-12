import ReferenceZone

/-!
# All lines through one mark within a prescribed sign distance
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

def code (S : Finset ℝ²) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (l : Line) :=
  seen h S (y l) (v l)

lemma change_mark (o : Ordered S T h v) (mark : Marked S T y) (el : l ∈ T)
    (ea : a ∈ S) (al : a ∈ l) :
    code S h v y l = seen h S a (v l) := by
  unfold code seen
  rw [o _ el _ (mark _ el).1 (mark _ el).2 _ ea al]

lemma inner_marks (u : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (ut : U ⊆ T) (ea : a ∈ S) (onA : ∀ l ∈ U, a ∈ l)
    (hi : ∀ l ∈ U, dist (code S h v y l) X ≤ d) :
    U.card ≤ 2*d+2 := by
  rcases U.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨l,i,lo⟩ := exists_min_image U v e
  obtain ⟨k,j,up⟩ := exists_max_image U v e
  have w : dist (seen h S a (v l)) (seen h S a (v k)) ≤ 2*d := by
    rw [←change_mark o mark (ut i) ea (onA _ i),←change_mark o mark (ut j) ea (onA _ j),
      two_mul]
    exact (triangle _ X _).trans (Nat.add_le_add (hi _ i) ((Belt.flip ..).le.trans (hi _ j)))
  let B := seen h S a (v l) ∆ seen h S a (v k)
  have size : B.card ≤ 2*d := by
    unfold Belt.dist at w
    rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..] at w
    exact w
  have cover : U ⊆ insert l (insert k (B.image fun p => line[ℝ,a,p])) := by
    intro t e
    rw [mem_insert,mem_insert]
    refine or_iff_not_imp_left.mpr fun nl => or_iff_not_imp_left.mpr fun nk => ?_
    have left := lt_of_le_of_ne (lo t e) (fun d => nl
      (o.unique sub ea (ut e) (onA _ e) (ut i) (onA _ i) d.symm))
    have right := lt_of_le_of_ne (up t e) (fun d => nk
      (o.unique sub ea (ut e) (onA _ e) (ut j) (onA _ j) d))
    obtain ⟨p,a',t',ne⟩ := History.partner (sub _ (ut e)) (onA t e)
    exact mem_image.mpr ⟨p,Broad.strict_cross u ea a' ne.symm
      (o _ (ut e) _ ea (onA _ e) _ a' t') left right a',
      line_through (sub _ (ut e)) (onA t e) t' ne⟩
  refine (card_le_card cover).trans ((card_insert_le ..).trans ?_)
  rw [show 2*d+2 = 2*d+1+1 by omega]
  exact Nat.add_le_add (le_trans (card_insert_le ..) (Nat.add_le_add (card_image_le.trans size) le_rfl)) le_rfl

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.change_mark
#print axioms OrchardRoots.Flow.inner_marks
