import StarDrawing
import StarBudget

/-!
# The number of separated sign regions visible to many sample points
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

lemma Arrayed.valid (o : Arrayed S h V d B f) (g : Good S h) : Valid (table S V B h f) := by
  constructor
  · exact fun _ u => (jumping.mp u).size
  · intro e u
    have w : Step S V B h f e := jumping.mp u
    exact insert_subset w.left (singleton_subset_iff.mpr w.right)
  · exact fun _ u => (jumping.mp u).pen
  · intro c e
    rcases mem_union.mp e with a|a
    · exact mem_product.mp (mem_filter.mp a).1
    exact mem_product.mp (mem_filter.mp a).1
  · intro c e
    rcases mem_union.mp e with a|a
    · exact (mem_filter.mp a).2.1
    exact (mem_filter.mp a).2.1
  · intro c e
    obtain ⟨a,_,z,_⟩ := mem_filter.mp e
    obtain ⟨i,j⟩ := mem_product.mp a
    have eq : (table S V B h f).vertices c = c.1.ends ∪ c.2.ends := by
      ext X
      simp only [Sheet.vertices,table,mem_union]
    rw [eq,card_union_of_disjoint z,(jumping.mp i).size,(jumping.mp j).size]
  exact o.planar g

theorem separated_sites (cap : NonCollinearFor 5 (S : Set ℝ²)) (g : Good S h)
    (dp : 0 < d) (big : threshold*d ≤ k) (sp : apart V d)
    (rich : ∀ X ∈ V, k ≤ (visible S h X d).card) :
    V.card*k ≤ 4*S.card ∨ V.card*k^3 ≤ weight*d*S.card^2 := by
  have kp : 0 < k := lt_of_lt_of_le (by unfold threshold;positivity) big
  obtain ⟨B,f,o⟩ := arrange sp (fun X i => card_pos.mp (kp.trans_le (rich X i)))
  exact (o.valid g).weighted dp big (o.cost rich) (o.few_clashing dp cap) (o.few_crossed g)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.valid
#print axioms OrchardRoots.Shore.separated_sites
