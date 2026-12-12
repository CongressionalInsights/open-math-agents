import CleanNeighbors

/-!
# The surviving jumps give simple edges and disjoint connectors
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

lemma Jump.at_src (i : Jump) : i.src ∈ i.ends := mem_insert_self ..
lemma Jump.at_dst (i : Jump) : i.dst ∈ i.ends := mem_insert_of_mem (mem_singleton_self _)

lemma same_source (c : Compatible S h f i j) (a : Step S V B h f i)
    (eq : i.ends = j.ends) : i.src = j.src ∧ i.dst = j.dst := by
  have u := c.same_side i.at_src (eq ▸ i.at_src)
  have w := c.same_side i.at_dst (eq ▸ i.at_dst)
  exact ⟨(u.resolve_right (fun q => a.diff q.1)).2,
    (w.resolve_left (fun q => a.diff q.1.symm)).2⟩

lemma Arrayed.simple (o : Arrayed S h V d B f) (g : Good S h)
    (a : Step S V B h f i) (b : Step S V B h f j)
    (c : Compatible S h f i j) (eq : i.ends = j.ends) : i = j := by
  obtain ⟨src,dst⟩ := same_source c a eq
  have u : i.src ∈ j.ends := eq ▸ i.at_src
  have v : i.dst ∈ j.ends := eq ▸ i.at_dst
  have l : f i.src j.pen < f i.dst j.pen := by rw [src,dst];exact b.lt
  by_cases same : i.pen = j.pen
  · exact o.ending a b same dst
  have p := no_two g a.pen b.pen (o.spaced _ a.left _ a.right a.diff)
    (o.ends a i.at_src).2 (o.ends a i.at_dst).2 (o.ends b u).2 (o.ends b v).2 a.lt l
    (ink_info (c.tag _ i.at_src u)).2 (ink_info (c.tag _ i.at_dst v)).2
    (fun h => c.left ⟨same,_,i.at_src,u,h⟩) (fun h => c.right ⟨Ne.symm same,_,u,i.at_src,h⟩)
    (fun h => c.left ⟨same,_,i.at_dst,v,h⟩) (fun h => c.right ⟨Ne.symm same,_,v,i.at_dst,h⟩)
  exact (same p).elim

lemma Arrayed.same_wire (o : Arrayed S h V d B f)
    (a : Step S V B h f i) (b : Step S V B h f j)
    (t₀ : onWire i f t) (t₁ : onWire j f t) (low : i.lo f ≤ j.lo f)
    (d : Disjoint i.ends j.ends) (eq : i.pen = j.pen) : False := by
  have high := t₁.1.trans t₀.2
  have q := b.src
  unfold Jump.lo at low high
  rw [←eq] at q low high
  exact disjoint_left.mp d (o.landing a q low high) j.at_src

lemma Arrayed.disjoint_edges (o : Arrayed S h V d B f)
    (a : Step S V B h f i) (b : Step S V B h f j) (ne : i ≠ j)
    (c : Compatible S h f i j) (safe : ¬ crosses h f i j) :
    Disjoint (i.arc f h) (j.arc f h) := by
  apply Set.disjoint_left.mpr
  intro z l r
  have no := o.disjoint_ends a b ne c l r
  obtain ⟨t,u,v,_⟩ := time_of_meeting a b l r
  have same : i.pen = j.pen := Classical.byContradiction fun q => safe ⟨q,no,z,l,r⟩
  rcases le_total (i.lo f) (j.lo f) with e|e
  · exact o.same_wire a b u v e no same
  exact o.same_wire b a v u e no.symm same.symm

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.simple
#print axioms OrchardRoots.Shore.Arrayed.disjoint_edges
