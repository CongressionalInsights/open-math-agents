import AdjacentOrders

/-!
# A budget for arbitrary global exclusions at adjacent edges
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good)
open History (Ordered Marked)
open OrchardRoots.Flow (code view partners)
open Belt (dist triangle)
open Track (supports)
open Shift (Tests)
open Recover (length)
open scoped EuclideanGeometry symmDiff

variable {S A B W : Finset ℝ²} {T U V G I : Finset Line} {l k j : Line}
    {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
    {E F : Finset (Line × Line)} {H K L J M C d r N m n : ℕ}
    {D : Tests (Fin (length M))}
open History (position Trio)
open Broad (Conflict collisions)
open Gap (Earlier index)
open Glass (rows)
open OrchardRoots.Flow (neighbors affected)
open Spacing (Distinct Spread)
variable {a p q : ℝ²} {i j b : Fin 4} {P Z : Finset (ℝ² × ℝ²)} {L₀ : ℕ}

def pastPairs (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (f : Line → Fin 4 → ℝ²)
    (d : ℕ) (P : Finset (ℝ² × ℝ²)) (i : Fin 4) :=
  (T ×ˢ T).filter fun e => Conflict S (rows S P) T v (role f i) (4*d+3) e.1 e.2

def charged (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (f : Line → Fin 4 → ℝ²)
    (d : ℕ) (P : Finset (ℝ² × ℝ²)) := univ.biUnion (pastPairs S T v f d P)

def forbidden (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (f : Line → Fin 4 → ℝ²)
    (d : ℕ) (P : Finset (ℝ² × ℝ²)) :=
  T.diag ∪ (charged S T v f d P ∪ (charged S T v f d (P.image Prod.swap)).image Prod.swap)

lemma count_charged (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ)
    (f : Line → Fin 4 → ℝ²) (d : ℕ) (P : Finset (ℝ² × ℝ²)) :
    (charged S T v f d P).card ≤
      ∑ i : Fin 4, collisions S (rows S P) T T v (role f i) (4*d+3) := by
  refine card_biUnion_le.trans (le_of_eq (sum_congr rfl ?_))
  intro i _
  unfold pastPairs collisions
  rw [card_filter,sum_product]
  exact sum_congr rfl fun _ _ => (card_filter ..).symm

theorem charge_bill (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S : Finset ℝ²} {T : Finset Line}
      {d : ℕ} {h : ℝ} {v : Line → ℝ} {f : Line → Fin 4 → ℝ²}
      {P : Finset (ℝ² × ℝ²)}, N ≤ d → N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
      Ordered S T h v → N*P.card ≤ S.card^2 →
      K*(charged S T v f d P).card ≤ S.card^2*d := by
  obtain ⟨J,jp,w⟩ := Broad.uniform_windows (28*K) (by positivity)
  refine ⟨J,jp,?_⟩
  intro S T d h v f P dn sn cap g s o z
  have dp : 0 < d := by omega
  have cl (i : Fin 4) (_ : i ∈ (univ : Finset (Fin 4))) :
      28*K*collisions S (rows S P) T T v (role f i) (4*d+3) ≤ S.card^2*(7*d) := by
    obtain ⟨x,y,t⟩ := s.three i
    exact (w (4*d+3) (by omega) sn cap g t o (E := rows S P) (fun _ _ => filter_subset ..)
      ((Nat.mul_le_mul_left _ (Glass.rows_count ..)).trans z)).le.trans
      (Nat.mul_le_mul_left _ (by omega))
  have tot := sum_le_sum cl
  rw [←mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at tot
  have e := (Nat.mul_le_mul_left (28*K) (count_charged S T v f d P)).trans tot
  rw [mul_assoc 28,mul_left_comm (S.card^2) 7] at e
  omega

theorem forbidden_bill (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S : Finset ℝ²} {T : Finset Line}
      {d : ℕ} {h : ℝ} {v : Line → ℝ} {f : Line → Fin 4 → ℝ²}
      {P : Finset (ℝ² × ℝ²)}, N ≤ d → N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
      Ordered S T h v → N*P.card ≤ S.card^2 →
      K*(forbidden S T v f d P).card ≤ S.card^2*d := by
  obtain ⟨N,np,u⟩ := charge_bill (3*K) (by positivity)
  refine ⟨N+3*K,by omega,?_⟩
  intro S T d h v f P dn sn cap g s o z
  have m : N*P.card ≤ S.card^2 := le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) z
  have a := u (by omega : N ≤ d) (by omega) cap g s o m
  have b := u (by omega : N ≤ d) (by omega) cap g s o (P := P.image Prod.swap)
    ((Nat.mul_le_mul_left _ card_image_le).trans m)
  have c : 3*K*T.diag.card ≤ S.card^2*d := by
    rw [diag_card,mul_comm]
    exact Nat.mul_le_mul (Flow.physical s.physical) (by omega)
  have i : (forbidden S T v f d P).card ≤ T.diag.card +
      ((charged S T v f d P).card + (charged S T v f d (P.image Prod.swap)).card) :=
    (card_union_le ..).trans (Nat.add_le_add_left
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _)
  refine (Nat.mul_le_mul_left _ i).trans ?_
  rw [mul_add,mul_add]
  rw [mul_assoc 3] at a b c
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.count_charged
#print axioms OrchardRoots.Frame.charge_bill
#print axioms OrchardRoots.Frame.forbidden_bill
