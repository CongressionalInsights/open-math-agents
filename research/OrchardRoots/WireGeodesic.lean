import StarQueue

/-!
# Additivity of sign distance on one wire forbids a reversal at an intersection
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

lemma middle_sign (i : Glass.bounds s u t) :
    (a ∈ seen h S p s ∧ a ∈ seen h S p t → a ∈ seen h S p u) ∧
    (a ∈ seen h S p u → a ∈ seen h S p s ∨ a ∈ seen h S p t) := by
  have g := Glass.between_height i p a h
  simp only [seen,mem_filter]
  constructor
  · rintro ⟨⟨j,b⟩,_,c⟩
    refine ⟨j,?_⟩
    rcases g with v|v
    · exact sub_pos.mp ((sub_pos.mpr b).trans_le v.1)
    exact sub_pos.mp ((sub_pos.mpr c).trans_le v.1)
  rintro ⟨j,b⟩
  rcases g with v|v
  · exact .inr ⟨j,sub_pos.mp ((sub_pos.mpr b).trans_le v.2)⟩
  exact .inl ⟨j,sub_pos.mp ((sub_pos.mpr b).trans_le v.2)⟩

lemma sweep_sum (S : Cell) (h : ℝ) (p : ℝ²) (i : Glass.bounds s u t) :
    dist (seen h S p s) (seen h S p u) + dist (seen h S p u) (seen h S p t) ≤
      dist (seen h S p s) (seen h S p t) := by
  let X := seen h S p s
  let Y := seen h S p u
  let Z := seen h S p t
  have mid (a) : (a ∈ X ∧ a ∈ Z → a ∈ Y) ∧ (a ∈ Y → a ∈ X ∨ a ∈ Z) :=
    middle_sign i
  have nd : Disjoint (X ∆ Y) (Y ∆ Z) := by
    apply disjoint_left.mpr
    intro a l r
    have := mid a
    simp only [mem_symmDiff] at l r
    tauto
  have sub : (X ∆ Y) ∪ (Y ∆ Z) ⊆ X ∆ Z := by
    intro a l
    have := mid a
    simp only [mem_union,mem_symmDiff] at l ⊢
    tauto
  rw [Glass.distance,Glass.distance,Glass.distance,←card_union_of_disjoint nd]
  exact card_le_card sub

lemma bend (A B X Y C : Cell) (a : dist X A ≤ 3*d) (b : dist Y B ≤ 3*d)
    (sum : dist A B + dist B C ≤ dist A C) :
    dist X Y + dist Y C ≤ dist X C + 12*d := by
  have l := triangle X A Y
  have k := triangle A B Y
  have u := triangle Y B C
  have r := triangle A X C
  rw [Belt.flip B Y] at k
  rw [Belt.flip A X] at r
  omega

lemma not_reversed {s' t' : ℝ} (far : 100*d < dist X Y)
    (a : dist X (seen h S p s) ≤ 3*d) (b : dist Y (seen h S p t) ≤ 3*d)
    (c : dist X (seen h S q s') ≤ 3*d) (e : dist Y (seen h S q t') ≤ 3*d)
    (m : s ≤ t) (n : s' ≤ t') (l : t ≤ u) (r : u ≤ s')
    (eq : val h u (chart p) = val h u (chart q)) : False := by
  have w := bend _ _ _ _ _ a b (sweep_sum S h p (t := u) (.inl ⟨m,l⟩))
  have z := bend _ _ _ _ _ e c (sweep_sum S h q (t := u) (.inr ⟨r,n⟩))
  have f : seen h S p u = seen h S q u := by unfold seen;rw [eq]
  rw [Belt.flip Y X,←f] at z
  omega

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.sweep_sum
#print axioms OrchardRoots.Shore.not_reversed
