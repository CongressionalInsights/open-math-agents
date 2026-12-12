import BinCollisions

/-!
# A common order with a small proportion of mistakes at every line
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked position)
open Zone (Good budget)
open Gap (index)
open OneCurve (key serial group friends)
open Broad (collisions Conflict seen)
open Belt (dist triangle)
open OrchardRoots.Flow (visible)
open scoped symmDiff
variable {S X Y : Finset ℝ²} {T U : Finset Line} {p q a : ℝ²}
    {y x z : Line → ℝ²} {l j k : Line} {v : Line → ℝ} {u h w s t b c : ℝ}
    {d g m n C J K N : ℕ} {B A : Line → ℕ}

theorem few_ordered (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
      {v : Line → ℝ} {y x z : Line → ℝ²} {h b c : ℝ}, N*(d+1) ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
      b ≠ 0 → c ≠ 0 →
      (∀ l ∈ T, (T.filter (Exceptions h b c v y x l)).card ≤ d) → C*T.card < S.card^2 := by
  obtain ⟨J,jp,close⟩ := Broad.uniform_windows (192*C^2) (by positivity)
  let N := loss C J*(J+1)
  have lp : 0 < loss C J := by unfold loss;positivity
  refine ⟨N,by unfold N;positivity,?_⟩
  intro S T d v y x z h b c big cap u tr o bp np err
  have large : N ≤ S.card := by rw [Nat.mul_succ] at big;omega
  have low : loss C J*d ≤ S.card := by
    have : loss C J ≤ N := Nat.le_mul_of_pos_right _ (by omega)
    exact le_trans (Nat.mul_le_mul this (Nat.le_succ _)) big
  obtain ⟨k,g,kp,dk,jg,fg,gn,ng⟩ := cut_size jp cp large low
  have gp := jp.trans_le jg
  have js : J ≤ S.card := (Nat.le_mul_of_pos_right J gp).trans gn
  have m : J*budget (friends S h g) S ≤ S.card^2 := by
    have w : budget (friends S h g) S ≤ S.card*g := by
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum fun q _ => OneCurve.friends_size (fun _ i _ j => u.injective i j) gp q
    refine (Nat.mul_le_mul_left _ w).trans ?_
    rw [mul_left_comm,sq]
    exact Nat.mul_le_mul_left _ gn
  exact balance jp cp kp dk fg gn (bin_traffic tr o bp np gp ng err k)
    (close g jg js cap u tr o (fun _ _ => filter_subset ..) m)

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.few_ordered
