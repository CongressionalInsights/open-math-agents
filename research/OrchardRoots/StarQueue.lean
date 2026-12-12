import StarEdges

/-!
# Uniqueness of an edge at a time with one endpoint convention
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

lemma Arrayed.beginning (o : Arrayed S h V d B f)
    (a : Step S V B h f i) (b : Step S V B h f j) (eq : i.pen = j.pen)
    (same : i.lo f = j.lo f) : i = j := by
  have ss := b.src
  have dd := b.dst
  have lp := b.lt
  have ft := b.immediate
  have hd := a.dst
  have ht := a.lt
  simp only [Jump.lo,Jump.hi] at same lp ht ft
  rw [←eq] at ss dd lp ft same
  have src := o.unique a.src ss same
  have u : i.hi f ≤ f j.dst i.pen := a.immediate _ dd (same.trans_lt lp)
  have w : f j.dst i.pen ≤ i.hi f := ft _ hd (same.symm.trans_lt ht)
  have dst := o.unique hd dd (le_antisymm u w)
  cases i;cases j
  simp only [Jump.mk.injEq]
  exact ⟨eq,src,dst⟩

lemma break_time (a : Step S V B h f i) (b : Step S V B h f j)
    (eq : i.pen = j.pen) (lt : i.lo f < j.lo f) : i.hi f ≤ j.lo f := by
  have z := b.src
  unfold Jump.lo at lt ⊢
  rw [←eq] at z lt ⊢
  exact a.immediate _ z lt

lemma Arrayed.at_time (o : Arrayed S h V d B f)
    (a : Step S V B h f i) (b : Step S V B h f j)
    (eq : i.pen = j.pen)
    (it : i.lo f ≤ t) (ti : t ≤ i.hi f) (jt : j.lo f ≤ t) (tj : t ≤ j.hi f)
    (same : (t = i.hi f) ↔ (t = j.hi f)) : i = j := by
  rcases lt_trichotomy (i.lo f) (j.lo f) with lt|e|lt
  · have u := break_time a b eq lt
    have z := same.mp (le_antisymm ti (u.trans jt))
    exact False.elim (b.lt.not_ge (z.symm.le.trans (ti.trans u)))
  · exact o.beginning a b eq e
  have u := break_time b a eq.symm lt
  have z := same.mpr (le_antisymm tj (u.trans it))
  exact False.elim (a.lt.not_ge (z.symm.le.trans (tj.trans u)))

lemma Arrayed.ending (o : Arrayed S h V d B f)
    (a : Step S V B h f i) (b : Step S V B h f j)
    (eq : i.pen = j.pen) (same : i.dst = j.dst) : i = j := by
  have h' : i.hi f = j.hi f := by unfold Jump.hi; rw [same,eq]
  exact o.at_time a b eq a.lt.le le_rfl (b.lt.le.trans h'.symm.le) h'.le (by rw [h'])

def stars (E : Finset Jump) (X : Cell) (p : ℝ²) :=
  E.filter fun e => e.pen = p ∧ X ∈ e.ends

lemma Arrayed.price (o : Arrayed S h V d B f) (X : Cell) (p : ℝ²) :
    (stars (jumps S V B h f) X p).card ≤ 2 := by
  refine le_trans (b := (univ : Finset Bool).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun i : Jump => decide (X = i.src))
  · exact fun _ _ => mem_univ _
  intro a i b j t
  obtain ⟨m,e,u⟩ := mem_filter.mp i
  obtain ⟨n,w,v⟩ := mem_filter.mp j
  have l := jumping.mp m
  have r := jumping.mp n
  have pen := e.trans w.symm
  by_cases g : X = a.src
  · have h : X = b.src := of_decide_eq_true (t.symm.trans (decide_eq_true g))
    exact o.beginning l r pen (by unfold Jump.lo;rw [pen,g.symm,h])
  have x : X ≠ b.src := fun z => g (of_decide_eq_true (t.trans (decide_eq_true z)))
  have aa := mem_singleton.mp ((mem_insert.mp u).resolve_left g)
  have bb := mem_singleton.mp ((mem_insert.mp v).resolve_left x)
  exact o.ending l r pen (aa.symm.trans bb)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.at_time
#print axioms OrchardRoots.Shore.Arrayed.price
