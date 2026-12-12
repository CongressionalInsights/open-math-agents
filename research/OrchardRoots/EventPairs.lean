import Sight

/-!
# All ordered pairs of nearby events, including disjoint lines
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

def neighbors (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d : ℕ) :=
  (T ×ˢ T).filter fun w => Belt.dist (code S h v y w.1) (code S h v y w.2) ≤ d

def linked (S : Finset ℝ²) (E : ℝ² → Finset ℝ²) (w : Line × Line) :=
  ∃ a ∈ S, a ∈ w.1 ∧ touches (E a) w.2

def affected (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d : ℕ) (E : ℝ² → Finset ℝ²) :=
  (neighbors S T h v y d).filter (linked S E)

lemma by_anchor (u : Good S h) (o : Ordered S T h v) (mark : Marked S T y)
    (sub : ∀ l ∈ T, l ∈ four S) (E : ℝ² → Finset ℝ²) (d : ℕ) :
    (affected S T h v y d E).card ≤
      ∑ a ∈ S, ((sight S T h v y a d).filter (touches (E a))).card*(2*d+2) := by
  let U := fun a => (sight S T h v y a d).filter (touches (E a))
  let F := fun (a : ℝ²) (k : Line) => T.filter fun j => a ∈ j ∧
    Belt.dist (code S h v y j) (code S h v y k) ≤ d
  let G := fun (a : ℝ²) (k : Line) => (F a k).image fun j => (j,k)
  have one (a) (e : a ∈ S) (k) : (G a k).card ≤ 2*d+2 := by
    have sub' : F a k ⊆ T := filter_subset ..
    exact card_image_le.trans (inner_marks (X := code S h v y k) u o mark sub sub' e
      (fun _ i => (mem_filter.mp i).2.1) (fun _ i => (mem_filter.mp i).2.2))
  have cover : affected S T h v y d E ⊆ S.biUnion fun a => (U a).biUnion (G a) := by
    rintro ⟨j,k⟩ e
    obtain ⟨b,a,ea,aj,w⟩ := mem_filter.mp e
    obtain ⟨c,z⟩ := mem_filter.mp b
    obtain ⟨i,l⟩ := mem_product.mp c
    refine mem_biUnion.mpr ⟨a,ea,mem_biUnion.mpr ⟨k,mem_filter.mpr
      ⟨mem_filter.mpr ⟨l,v j,?_⟩,w⟩,mem_image.mpr ⟨j,mem_filter.mpr ⟨i,aj,z⟩,rfl⟩⟩⟩
    rw [←change_mark o mark i ea aj,Belt.flip]
    exact z
  refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun a ea => ?_))
  exact card_biUnion_le_card_mul _ _ _ (fun k _ => one a ea k)

lemma all_pairs (mark : Marked S T y) (d : ℕ) :
    affected S T h v y d (fun _ => S) = neighbors S T h v y d := by
  refine filter_true_of_mem fun w e => ?_
  obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp e).1
  exact ⟨_,(mark _ a).1,(mark _ a).2,_,mark _ b⟩

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.by_anchor
#print axioms OrchardRoots.Flow.all_pairs
