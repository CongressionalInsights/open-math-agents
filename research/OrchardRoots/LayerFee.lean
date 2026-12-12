import GuardCharge
import ManyGuards

/-!
# Double counting strict separators on one distance scale
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

def layer (S : Finset ℝ²) (h : ℝ) (d H R : ℕ) :=
  (S ×ˢ S).filter fun z => ∃ X s t, Observation S h d H R z.1 z.2 X s t

theorem layer_size (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (H : ℕ) (dp : 0 < d) (big : 224*d ≤ R)
    (mp : 0 < m) (jp : 0 < J) (e : R = J*m) :
    (layer S h d H R).card*R^2 ≤ 160*S.card^2*localFee R d H J m := by
  let V := layer S h d H R
  rcases V.eq_empty_or_nonempty with z|k
  · change V.card*R^2 ≤ _
    simp [z]
  obtain ⟨_,l⟩ := k
  obtain ⟨_,X,s,t,w⟩ := mem_filter.mp l
  have rn := obs_size w
  let F := fun (z : ℝ² × ℝ²) (a : ℝ²) => z ∈ charged S h d H R a
  have low (z) (i : z ∈ V) : R ≤ 16*(S.filter (F z)).card := by
    obtain ⟨m,X,s,t,o⟩ := mem_filter.mp i
    refine (guards_size o cap dp big).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro a u
    obtain ⟨j,c⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨j,mem_filter.mpr ⟨m,X,s,t,o,c⟩⟩
  have high (a) (ea : a ∈ S) : (V.filter fun z => F z a).card*R ≤
      10*S.card*localFee R d H J m :=
    (Nat.mul_le_mul_right _ (card_le_card
      (show (V.filter fun z => F z a) ⊆ charged S h d H R a from
        fun _ i => (mem_filter.mp i).2))).trans (charged_size g cap ea H dp (by omega) rn mp jp e)
  have lift : ∑ z ∈ V, (S.filter (F z)).card =
      ∑ a ∈ S, (V.filter fun z => F z a).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow F
  have x := sum_le_sum low
  rw [sum_const,smul_eq_mul,←mul_sum,lift] at x
  have y := sum_le_sum high
  rw [←sum_mul,sum_const,smul_eq_mul] at y
  calc
    _ = V.card*R*R := by rw [sq,mul_assoc]
    _ ≤ _ := (Nat.mul_le_mul_right R x).trans (by
      rw [mul_assoc 16]
      exact (Nat.mul_le_mul_left _ y).trans_eq (by ring))

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.layer_size
