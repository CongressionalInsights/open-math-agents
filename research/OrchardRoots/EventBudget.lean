import EventPairs

/-!
# A uniform estimate for all sixteen mark pairs
-/

namespace OrchardRoots.Flow
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}

theorem close_size :
    ∃ M L : ℕ, 0 < M ∧ 0 < L ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, M ≤ S.card → M ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y →
        (neighbors S T h v y d).card ≤ L*(S.card^2*d^2) := by
  obtain ⟨M,L,mp,lp,w⟩ := sight_size
  refine ⟨M,4*L,mp,by positivity,?_⟩
  intro S T d v h y ms md cap u sub o mark
  rw [←all_pairs mark d]
  refine (by_anchor u o mark sub _ _).trans ?_
  have b (a) (_ : a ∈ S) : ((sight S T h v y a d).filter (touches S)).card*(2*d+2) ≤
      L*S.card*d*(4*d) := Nat.mul_le_mul ((card_filter_le ..).trans
        (w (a := a) ms md cap u sub o mark)) (by omega)
  refine (sum_le_sum b).trans_eq ?_
  rw [sum_const,smul_eq_mul]
  ring

theorem event_bill (C : ℕ) (cp : 0 < C) :
    ∃ M K : ℕ, 0 < M ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ} {E : ℝ² → Finset ℝ²}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, M ≤ S.card → M ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y → (∀ a ∈ S, E a ⊆ S) →
        C*(affected S T h v y d E).card ≤ 4*(S.card^2 + K*(budget E S+S.card))*d^2 := by
  obtain ⟨M,K,mp,w⟩ := sight_bound C cp
  refine ⟨M,K,mp,?_⟩
  intro S T d E v h y ms md cap u sub o mark es
  refine (Nat.mul_le_mul_left C (by_anchor u o mark sub E d)).trans ?_
  have each (a) (e : a ∈ S) := w (a := a) ms md cap u sub o mark (es _ e)
  have b := sum_le_sum each
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←sum_mul,←mul_sum,sum_add_distrib,
    sum_const,smul_eq_mul,mul_one] at b
  rw [←sum_mul,←mul_assoc]
  refine (Nat.mul_le_mul b (show 2*d+2 ≤ 4*d by omega)).trans_eq ?_
  unfold Zone.budget
  ring

theorem few_linked (K : ℕ) (kp : 0 < K) :
    ∃ J : ℕ, 0 < J ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ} {E : ℝ² → Finset ℝ²}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ S.card → J ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y → (∀ a ∈ S, E a ⊆ S) →
        J*budget E S ≤ S.card^2 →
        K*(affected S T h v y d E).card < S.card^2*d^2 := by
  obtain ⟨M,L,p,w⟩ := event_bill (13*K) (by positivity)
  refine ⟨M+L,by omega,?_⟩
  intro S T d E v h y ms md cap u sub o mark es b
  have lo := w ((Nat.le_add_right ..).trans ms) ((Nat.le_add_right ..).trans md) cap u sub o mark es
  have a : L*budget E S ≤ S.card^2 := (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans b
  have c : L*S.card ≤ S.card^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have z : S.card^2+L*(budget E S+S.card) ≤ 3*S.card^2 := by rw [mul_add];omega
  have k := lo.trans ((Nat.mul_le_mul_right (d^2) (Nat.mul_le_mul_left 4 z)).trans_eq
    (by ring : 4*(3*S.card^2)*d^2 = 12*(S.card^2*d^2)))
  have n : 0 < S.card := by omega
  have q : 0 < d := by omega
  have pos : 0 < S.card^2*d^2 := by positivity
  rw [mul_assoc] at k
  omega

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.close_size
#print axioms OrchardRoots.Flow.event_bill
#print axioms OrchardRoots.Flow.few_linked
