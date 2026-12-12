import GrowingBudget
import VisibleCrowds

/-!
# The total number of pairs near any large visible set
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
open Track (Busy)
variable {M N L C H R : ℕ}

def Light (S : Cell) (h : ℝ) (N M : ℕ) :=
  ∀ X : Cell, ∀ d : ℕ, N*(d+1) ≤ S.card → (visible S h X d).card ≤ M

lemma Light.end_at (thin : Light S h N M) (dp : 0 < d) (nk : 2*N*d ≤ k)
    (late : M < k) : crowd S h d k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p i
  obtain ⟨_,X,_,size,_⟩ := mem_filter.mp i
  have s := size.trans (show (visible S h X d).card ≤ S.card from card_filter_le ..)
  have a : N*(d+1) ≤ S.card := by
    rw [mul_comm 2,mul_assoc] at nk
    exact (Nat.mul_le_mul_left _ (show d+1 ≤ 2*d by omega)).trans (nk.trans s)
  exact late.not_ge (size.trans (thin X d a))

lemma Light.total (cap : NonCollinearFor 5 (S : Set ℝ²)) (g : Good S h)
    (thin : Light S h N M) (limit : M < k+r) (dp : 0 < d)
    (big : threshold*d ≤ k) (nk : 2*N*d ≤ k) :
    k*(crowd S h d k).card ≤ potential S.card M d k := by
  induction r generalizing d k with
  | zero =>
    rw [thin.end_at dp nk (by omega),card_empty,mul_zero]
    exact Nat.zero_le _
  | succ r ih =>
    by_cases km : k ≤ M
    · obtain ⟨V,a,i,stop⟩ := stopping S h d k
      have kp : 0 < k := lt_of_lt_of_le (by unfold threshold;positivity) big
      refine grow_cost km stop (separated_sites cap g dp big a i)
        (ih (k := 256*k) (d := 128*d) (by omega) (by positivity) ?_ ?_)
      · rw [mul_left_comm threshold]
        omega
      rw [mul_left_comm (2*N)]
      omega
    rw [thin.end_at dp nk (by omega),card_empty,mul_zero]
    exact Nat.zero_le _

lemma pay_all (n m k d z C : ℕ) (kp : 0 < k) (small : (4*C*fee)*m ≤ n)
    (lo : (4*C*fee)*d ≤ k) (bound : k*z ≤ potential n m d k) : C*z ≤ n^2 := by
  have a : 2*C*fee*((2*m-k)*n*k) ≤ k*n^2 := by
    calc
      _ ≤ 2*C*fee*((2*m)*n*k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
      _ = (4*C*fee*m)*n*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right k (Nat.mul_le_mul_right n small)
      _ = _ := by ring
  have b : 2*C*fee*(2*d*n^2) ≤ k*n^2 := by
    rw [show 2*C*fee*(2*d*n^2) = (4*C*fee*d)*n^2 by ring]
    exact Nat.mul_le_mul_right _ lo
  apply Nat.le_of_mul_le_mul_left _ (mul_pos (by decide : 0 < 2) kp)
  calc
    _ = 2*C*(k*z) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = 2*C*fee*((2*m-k)*n*k)+2*C*fee*(2*d*n^2) := by unfold potential;ring
    _ ≤ _ := Nat.add_le_add a b
    _ = _ := by ring

theorem large_regions (C R : ℕ) (cp : 0 < C) (rp : 0 < R) :
    ∃ H : ℕ, 0 < H ∧ ∀ {S : Cell} {T : Finset Line} {d : ℕ} {h : ℝ}, 0 < d →
      NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) → Busy S T R →
      C*(crowd S h (9*d) (H*d)).card ≤ S.card^2 := by
  have lp : 0 < 4*C*fee := by unfold fee;positivity
  obtain ⟨N,np,f⟩ := Vista.uniform_view _ R lp rp
  let H := (threshold + 2*N + 4*C*fee)*9
  have hp : 0 < H := Nat.mul_pos (lp.trans_le (Nat.le_add_left ..)) (by decide)
  refine ⟨H,hp,?_⟩
  intro S T d h dp cap u sub busy
  let M := S.card / (4*C*fee)
  have thin : Light S h N M := by
    intro X k le
    exact (Nat.le_div_iff_mul_le lp).mpr ((mul_comm ..).le.trans (f (X := X) le cap u sub busy).le)
  have a : H*d = (threshold+2*N+4*C*fee)*(9*d) := mul_assoc ..
  apply pay_all _ M (H*d) (9*d) _ C (Nat.mul_pos hp dp) (Nat.mul_div_le ..)
  · rw [a]
    exact Nat.mul_le_mul_right _ (by omega)
  exact thin.total cap u (r := M+1) (by omega) (by positivity)
    (by rw [a];exact Nat.mul_le_mul_right _ (by omega))
    (by rw [a];exact Nat.mul_le_mul_right _ (by omega))

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Light.total
#print axioms OrchardRoots.Shore.large_regions
