import StrongNeighborhood

/-!
# Separation and locality of almost every neighbor, without a density assumption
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
open OrchardRoots.Flow (neighbors code sight pool view affected)
open History (Marked Ordered)
variable {T U : Finset Line} {l k : Line} {y : Line → ℝ²} {v₀ : Line → ℝ}
  {E : ℝ² → Finset ℝ²} {i : Line × Line} {r₀ : ℕ}

theorem almost_all (C K : ℕ) (cp : 0 < C) (kp : 0 < K) :
    ∃ N H L J : ℕ, 0 < N ∧ 0 < H ∧ 0 < L ∧ 0 < J ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d r : ℕ}
        {v₀ : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, N ≤ S.card → N ≤ d → 0 < r → J*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v₀ → Marked S T y →
        C*(T.filter fun l => ¬ compact S h d H (code S h v₀ y l) ∨
          d^2 ≤ K*(unfit S T h v₀ y d r H L l).card).card < S.card^2 := by
  obtain ⟨M,P,mp,pp,w⟩ := Flow.few_large (3*C) (by positivity)
  obtain ⟨N,np,f⟩ := all_observations (3*C*(2*K)) (by positivity)
  obtain ⟨L,lp,z⟩ := f (P*9) (by positivity)
  refine ⟨M+N,P*9,L,Spacing.factor (3*C) (2*K),by omega,by positivity,lp,
    by unfold Spacing.factor;positivity,?_⟩
  intro S T d r v₀ h y m n rp rd cap g sub o mark
  have dp : 0 < d := by omega
  let A := T.filter fun l => P*(9*d) < (pool S h v₀ y (9*d) l).card
  let B := Spacing.losses T (failed S T h v₀ y d d (P*9) L) (2*K) d
  let D := Spacing.losses T (Spacing.alerts S T h v₀ y d r) (2*K) d
  have a : 3*C*A.card ≤ S.card^2 := w (by omega) (by omega) cap g sub o mark
  have b : 3*C*B.card < S.card^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ d^2 from Nat.zero_le _)
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Spacing.row_budget T _ _ _)).trans_lt ?_
    rw [← mul_assoc]
    exact z (by omega) (by omega) dp cap g sub o mark
  have c : 3*C*D.card ≤ S.card^2 :=
    Spacing.few_losses g cap o mark sub (by positivity) (by positivity) rp rd
  have cov : (T.filter fun l => ¬ compact S h d (P*9) (code S h v₀ y l) ∨
      d^2 ≤ K*(unfit S T h v₀ y d r (P*9) L l).card) ⊆ A ∪ (B ∪ D) := by
    intro l i
    obtain ⟨j,x⟩ := mem_filter.mp i
    by_contra no
    have small : compact S h d (P*9) (code S h v₀ y l) := by
      unfold compact
      rw [mul_assoc]
      exact le_of_not_gt fun h => no (mem_union_left _ (mem_filter.mpr ⟨j,h⟩))
    have e : l ∉ B := fun e => no (mem_union_right _ (mem_union_left _ e))
    have f : l ∉ D := fun e => no (mem_union_right _ (mem_union_right _ e))
    exact (unfit_bound g o mark sub j small e f).not_ge (x.resolve_left (not_not.mpr small))
  have h' := Nat.mul_le_mul_left C ((card_le_card cov).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)))
  rw [mul_assoc 3] at a b c
  rw [mul_add,mul_add] at h'
  omega

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.almost_all
