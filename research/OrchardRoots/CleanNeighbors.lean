import CrossedEdges

/-!
# Excluding repeated ends and meetings of adjacent arcs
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

def ink (i : Jump) (X : Cell) : Fin 4 :=
  if X = i.src then (if i.pen ∈ X then 0 else 1) else (if i.pen ∈ X then 2 else 3)

lemma ink_info (e : ink i X = ink j X) :
    (X = i.src ↔ X = j.src) ∧ (i.pen ∈ X ↔ j.pen ∈ X) := by
  unfold ink at e
  split_ifs at e <;> simp_all

structure Compatible (S : Cell) (h : ℝ) (f : Cell → ℝ² → ℝ) (i j : Jump) : Prop where
  tag : ∀ X ∈ i.ends, X ∈ j.ends → ink i X = ink j X
  left : ¬ enemies S h f i j
  right : ¬ enemies S h f j i

lemma Compatible.time (c : Compatible S h f i j)
    (a : Step S V B h f i) (b : Step S V B h f j)
    (ne : i.pen ≠ j.pen) (x : X ∈ i.ends) (y : X ∈ j.ends)
    (hit : val h u (chart i.pen) = val h u (chart j.pen)) :
    (f X i.pen < u ∧ u < f X j.pen) ∨ (f X j.pen < u ∧ u < f X i.pen) :=
  opposite a.pen b.pen (ink_info (c.tag X x y)).2
    (fun k => c.left ⟨ne,X,x,y,k⟩) (fun k => c.right ⟨ne.symm,X,y,x,k⟩) hit

lemma Compatible.same_side (c : Compatible S h f i j) (x : X ∈ i.ends) (y : X ∈ j.ends) :
    (X = i.src ∧ X = j.src) ∨ (X = i.dst ∧ X = j.dst) := by
  have a := (ink_info (c.tag X x y)).1
  by_cases h : X = i.src
  · exact .inl ⟨h,a.mp h⟩
  exact .inr ⟨mem_singleton.mp ((mem_insert.mp x).resolve_left h),
    mem_singleton.mp ((mem_insert.mp y).resolve_left (h ∘ a.mpr))⟩

lemma Compatible.no_hit (c : Compatible S h f i j)
    (a : Step S V B h f i) (b : Step S V B h f j) (ne : i.pen ≠ j.pen)
    (x : X ∈ i.ends) (y : X ∈ j.ends) (l : z ∈ i.arc f h) (r : z ∈ j.arc f h) : False := by
  obtain ⟨u,g,k,hit⟩ := time_of_meeting a b l r
  have w := c.time a b ne x y hit
  rcases c.same_side x y with e|e
  · have q : f X i.pen ≤ u := e.1.symm ▸ g.1
    have d : f X j.pen ≤ u := e.2.symm ▸ k.1
    exact w.elim (fun v => v.2.not_ge d) (fun v => v.2.not_ge q)
  have q : u ≤ f X i.pen := e.1.symm ▸ g.2
  have d : u ≤ f X j.pen := e.2.symm ▸ k.2
  exact w.elim (fun v => v.1.not_ge q) (fun v => v.1.not_ge d)

lemma Arrayed.disjoint_ends (o : Arrayed S h V d B f)
    (a : Step S V B h f i) (b : Step S V B h f j) (ne : i ≠ j)
    (c : Compatible S h f i j) (l : z ∈ i.arc f h) (r : z ∈ j.arc f h) :
    Disjoint i.ends j.ends := by
  apply disjoint_left.mpr
  intro X x y
  by_cases p : i.pen = j.pen
  · rcases c.same_side x y with w|w
    · exact ne (o.beginning a b p (by unfold Jump.lo; rw [p,w.1.symm,w.2]))
    exact ne (o.ending a b p (w.1.symm.trans w.2))
  exact c.no_hit a b p x y l r

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.ink_info
#print axioms OrchardRoots.Shore.Compatible.no_hit
#print axioms OrchardRoots.Shore.Arrayed.disjoint_ends
