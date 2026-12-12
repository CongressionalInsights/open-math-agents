import JointEdges

/-!
# Charging all remote intersections to the two supporting wires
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

def onWire (i : Jump) (f : Cell → ℝ² → ℝ) (t : ℝ) := i.lo f ≤ t ∧ t ≤ i.hi f

def active (E : Finset Jump) (f : Cell → ℝ² → ℝ) (p : ℝ²) (t : ℝ) :=
  E.filter fun e => e.pen = p ∧ onWire e f t

lemma time_of_meeting (a : Step S V B h f i) (b : Step S V B h f j)
    (l : z ∈ i.arc f h) (r : z ∈ j.arc f h) :
    ∃ t, onWire i f t ∧ onWire j f t ∧ val h t (chart i.pen) = val h t (chart j.pen) := by
  obtain ⟨s,sl,sr,eq⟩ := loc_segment a.lt.le l
  obtain ⟨t,tl,tr,w⟩ := loc_segment b.lt.le r
  obtain ⟨rfl,hit⟩ := loc_eq (eq.symm.trans w)
  exact ⟨_,⟨sl,sr⟩,⟨tl,tr⟩,hit⟩

lemma Arrayed.two_active (o : Arrayed S h V d B f) (p : ℝ²) (t : ℝ) :
    (active (jumps S V B h f) f p t).card ≤ 2 := by
  refine le_trans (b := (univ : Finset Bool).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun i : Jump => decide (t = i.hi f))
  · exact fun _ _ => mem_univ _
  intro i a j b r
  obtain ⟨l,g,lt,u⟩ := mem_filter.mp a
  obtain ⟨q,w,lt',u'⟩ := mem_filter.mp b
  exact o.at_time (jumping.mp l) (jumping.mp q) (g.trans w.symm) lt u lt' u'
    (decide_eq_decide.mp r)

lemma Arrayed.few_crossed (o : Arrayed S h V d B f) (g : Good S h) :
    (crossed h f (jumps S V B h f)).card ≤ 4*S.card^2 := by
  let E := jumps S V B h f
  let pairs := fun w : ℝ² × ℝ² =>
    active E f w.1 (Spacing.time h w.1 w.2) ×ˢ active E f w.2 (Spacing.time h w.1 w.2)
  have small (w) : (pairs w).card ≤ 4 := by
    rw [show 4 = 2*2 by decide]
    unfold pairs
    rw [card_product]
    exact Nat.mul_le_mul (o.two_active ..) (o.two_active ..)
  have sub : crossed h f E ⊆ (S ×ˢ S).biUnion pairs := by
    rintro ⟨i,j⟩ e
    obtain ⟨a,ne,_,z,l,r⟩ := mem_filter.mp e
    obtain ⟨b,c⟩ := mem_product.mp a
    obtain ⟨p,q⟩ := And.intro (jumping.mp b) (jumping.mp c)
    obtain ⟨t,u,v,hit⟩ := time_of_meeting p q l r
    have same := Zone.unique_time g p.pen q.pen ne hit (Spacing.tie g p.pen q.pen ne)
    rw [same] at u v
    exact mem_biUnion.mpr ⟨(i.pen,j.pen),mem_product.mpr ⟨p.pen,q.pen⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨b,rfl,u⟩,mem_filter.mpr ⟨c,rfl,v⟩⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 4 (fun w _ => small w)).trans_eq ?_)
  rw [card_product,sq,mul_comm 4]

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.two_active
#print axioms OrchardRoots.Shore.Arrayed.few_crossed
