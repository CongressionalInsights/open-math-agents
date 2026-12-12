import TangentSides

/-!
# Only a bounded number of incompatible edges at either end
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

def Jump.bad (S : Cell) (h : ℝ) (f : Cell → ℝ² → ℝ) (i : Jump) (X : Cell) (q : ℝ²) :=
  q ∈ Glass.errors S X h i.pen (f X i.pen)

def enemies (S : Cell) (h : ℝ) (f : Cell → ℝ² → ℝ) (i j : Jump) :=
  i.pen ≠ j.pen ∧ ∃ X ∈ i.ends, X ∈ j.ends ∧ i.bad S h f X j.pen

def clashing (S : Cell) (h : ℝ) (f : Cell → ℝ² → ℝ) (E : Finset Jump) :=
  (E ×ˢ E).filter fun a => enemies S h f a.1 a.2

def crosses (h : ℝ) (f : Cell → ℝ² → ℝ) (i j : Jump) :=
  i.pen ≠ j.pen ∧ Disjoint i.ends j.ends ∧ ∃ z ∈ i.arc f h, z ∈ j.arc f h

def crossed (h : ℝ) (f : Cell → ℝ² → ℝ) (E : Finset Jump) :=
  (E ×ˢ E).filter fun a => crosses h f a.1 a.2

lemma Step.size (v : Step S V B h f i) : i.ends.card = 2 :=
  card_pair v.diff

lemma Arrayed.ends (o : Arrayed S h V d B f) (e : Step S V B h f i)
    (x : X ∈ i.ends) : X ∈ V ∧ dist X (seen h S i.pen (f X i.pen)) ≤ 3*d := by
  rcases mem_insert.mp x with rfl|t
  · exact ⟨e.left,o.distance e.left (o.start e)⟩
  have a := mem_singleton.mp t
  rw [a]
  exact ⟨e.right,o.distance e.right (o.finish e)⟩

lemma Arrayed.short (o : Arrayed S h V d B f) (dp : 0 < d)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (e : Step S V B h f i) :
    ((jumps S V B h f).filter (enemies S h f i)).card ≤ 32*d := by
  let E := jumps S V B h f
  let cost := fun X => Glass.errors S X h i.pen (f X i.pen)
  let L := fun X => (cost X).biUnion (stars E X)
  have z (X) (x : X ∈ i.ends) : (L X).card ≤ 16*d := by
    have size := Glass.errors_size cap (o.ends e x).2
    exact (card_biUnion_le_card_mul _ _ 2 (fun _ _ => o.price _ _)).trans
      ((Nat.mul_le_mul_right _ size).trans (by omega))
  have sub : E.filter (enemies S h f i) ⊆ i.ends.biUnion L := by
    intro j ej
    obtain ⟨a,_,X,u,w,r⟩ := mem_filter.mp ej
    exact mem_biUnion.mpr ⟨X,u,mem_biUnion.mpr ⟨j.pen,r,mem_filter.mpr ⟨a,rfl,w⟩⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ _ z).trans (by rw [e.size];omega))

lemma Arrayed.few_clashing (o : Arrayed S h V d B f) (dp : 0 < d)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (clashing S h f (jumps S V B h f)).card ≤ 32*d*(jumps S V B h f).card := by
  let E := jumps S V B h f
  have z : (clashing S h f E).card = ∑ i ∈ E, (E.filter (enemies S h f i)).card := by
    unfold clashing
    rw [card_filter,sum_product]
    exact sum_congr rfl fun _ _ => (card_filter ..).symm
  rw [z,mul_comm (32*d),←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i e => o.short dp cap (jumping.mp e)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Arrayed.short
#print axioms OrchardRoots.Shore.Arrayed.few_clashing
