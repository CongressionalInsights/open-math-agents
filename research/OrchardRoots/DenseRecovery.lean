import LinearRequests

/-!
# Uniform algebraic recovery from arbitrary pivot sets on a common large family of original lines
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

/-- The original lines and all their marks are selected before any request or pivot set.
Each label can be requested linearly often. Blocks from different requests are
disjoint and omit all requested labels. -/
theorem dense_recovery (C h : ℕ) (cp : 0 < C) (hp : 2 ≤ h) :
    ∃ m : ℕ, 4*(h*C) ≤ m ∧ ∃ D : Tests (Fin (length (h*C))),
      (∀ a (Q : Finset P), (∀ x ∈ Q, contains D a x) → Q.card ≤ (degree D)^2) ∧
      ∀ {S : Finset ℝ²} {T : Finset Sweep.Line},
        h*C*m+1 ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
        (∀ l ∈ T, l ∈ four S) → S.card^2 ≤ C*T.card →
        ∃ U ⊆ T, ∃ B ⊆ S, supports S B U ∧ h*(T.card-U.card) ≤ T.card ∧
          ∀ (I : Type) (Q : Finset I) (W : Finset ℝ²)
            (target : I → ℝ²) (source : I → Finset ℝ²),
            (∀ i ∈ Q, target i ∈ B ∧ source i ⊆ B ∧ ∀ l ∈ U, touches (source i) l) →
            h*C*(4*(h*C)*(W.card + (52*m+1)*Q.card)) ≤ S.card →
            ∃ F, Many B U (h*C) m D Q (W ∪ Q.image target) target source F := by
  have hc : 0 < h*C := Nat.mul_pos (by omega) cp
  obtain ⟨m,big,D,d,bound⟩ := works _ hc
  refine ⟨m,big,D,bound,?_⟩
  intro S T n cap sub mass
  obtain ⟨U,ut,B,bs,r,busy,cost,u⟩ := dense_restriction sub (h*C)
  have loss : h*(T.card-U.card) ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ cp
    rw [←mul_assoc,mul_comm C h,Nat.mul_sub]
    have e := cost.trans (Nat.add_le_add_left mass _)
    omega
  have ne : U.Nonempty := by
    by_contra! no
    have t := Motion.dense_nonempty (show 0 < S.card by omega) mass
    rw [no,card_empty,Nat.sub_zero] at loss
    have j := Nat.mul_le_mul_right T.card hp
    have := card_pos.mpr t
    omega
  have mb : m ≤ B.card :=
    Nat.le_of_mul_le_mul_left ((show h*C*m ≤ S.card by omega).trans (u ne)) hc
  refine ⟨U,ut,B,bs,r,loss,?_⟩
  intro I Q W target source yes budget
  apply requests d mb (cap.subset bs) (fun _ e => (r _ e).1) busy target source Q yes
  apply Nat.le_of_mul_le_mul_left _ hc
  refine le_trans ?_ (budget.trans (u ne))
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  rw [add_mul,one_mul]
  have sz : (W ∪ Q.image target).card ≤ W.card + Q.card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  omega

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.dense_recovery
