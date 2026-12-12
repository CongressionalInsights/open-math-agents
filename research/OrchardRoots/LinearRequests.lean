import UniformRecovery

/-!
# Linearly many requested labels can use disjoint groups of original witnesses
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

variable {t : Fin 4 → ℝ²} {i : Fin 4}

variable {J I : Type} {R : ℝ² → Finset ℝ²}

structure Many (S : Finset ℝ²) (T : Finset Sweep.Line) (C m : ℕ) (D : Tests (Fin (length C)))
    (Q : Finset I) (W : Finset ℝ²) (target : I → ℝ²) (source : I → Finset ℝ²)
    (F : I → Finset ℝ²) : Prop where
  all : ∀ i ∈ Q, Recovery S (source i) (F i) T D (scale C) m (target i)
  clean : ∀ i ∈ Q, Disjoint (F i) W
  disjoint : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → Disjoint (F i) (F j)

theorem requests {D : Tests (Fin (length C))} (d : Works C m D)
    (big : m ≤ S.card) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (sub : ∀ l ∈ T, l ∈ four S) (busy : Busy S T C)
    (target : I → ℝ²) (source : I → Finset ℝ²) (Q : Finset I)
    (yes : ∀ i ∈ Q, target i ∈ S ∧ source i ⊆ S ∧ ∀ l ∈ T, touches (source i) l)
    (budget : 4*C*(W.card + 52*m*Q.card) ≤ S.card) :
    ∃ F, Many S T C m D Q W target source F := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,⟨by simp,by simp,by simp⟩⟩
  | @insert i Q ni ih =>
    have shrunk : 4*C*(W.card + 52*m*Q.card) ≤ S.card :=
      le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (card_le_card (subset_insert i Q))) _)) budget
    obtain ⟨F,h⟩ := ih (fun j hj => yes j (mem_insert_of_mem hj)) shrunk
    let V := W ∪ Q.biUnion F
    have small : 4*C*V.card ≤ S.card := by
      have bound := sum_le_sum (fun i hi => (h.all i hi).2.1)
      rw [sum_const,smul_eq_mul,mul_comm] at bound
      exact (Nat.mul_le_mul_left _ ((card_union_le ..).trans
        (Nat.add_le_add_left (card_biUnion_le.trans bound) _))).trans shrunk
    obtain ⟨p,z,f⟩ := yes i (mem_insert_self ..)
    obtain ⟨A,s,u⟩ := d big cap sub busy z f small p
    have avoid : Disjoint A V := disjoint_left.mpr (fun _ e => (mem_sdiff.mp (s e)).2)
    have next (j) (hj : j ∈ Q) : Disjoint A (F j) :=
      avoid.mono_right (fun _ e => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,e⟩))
    let G := Function.update F i A
    have eq : G i = A := Function.update_self ..
    have old (j) (hj : j ∈ Q) : G j = F j :=
      Function.update_of_ne (fun e : j = i => ni (e ▸ hj)) ..
    refine ⟨G,⟨?_,?_,?_⟩⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|e
      · rw [eq];exact u
      rw [old j e];exact h.all _ e
    · intro j hj
      rcases mem_insert.mp hj with rfl|e
      · rw [eq];exact avoid.mono_right subset_union_left
      rw [old j e];exact h.clean _ e
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|e <;> rcases mem_insert.mp hk with rfl|f
    · exact (ne rfl).elim
    · rw [eq,old k f];exact next k f
    · rw [old j e,eq];exact (next j e).symm
    rw [old j e,old k f]; exact h.disjoint j e k f ne

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.requests
