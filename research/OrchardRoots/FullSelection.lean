import FullFrame

/-!
# A single choice of partners works for all point pairs on all six lines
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
variable {u e : Line × Line} {t s : Line} {o : Order4} {c b' : Fin 4} {Q R : ℕ}
open Shore (failing confined)
open Spacing (join)
open OrchardRoots.Flow (visible)
variable {w : ℕ}

lemma triple_cost (a : 3*K*P.card ≤ n) (b : 3*K*Z.card ≤ n)
    {Y : Finset (ℝ² × ℝ²)} (c : 3*K*Y.card ≤ n) : K*(P ∪ (Z ∪ Y)).card ≤ n := by
  refine (Nat.mul_le_mul_left _ ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))).trans ?_
  rw [mul_add,mul_add]
  rw [mul_assoc 3] at a b c
  omega

/-- Besides the full set of cross-line separation tests, impose an arbitrary sparse
relation to avoid, together with two confinement estimates in the original sample. -/
theorem full_frames (C : ℕ) (cp : 0 < C) :
    ∃ H L Q R : ℕ, 0 < H ∧ 0 < L ∧ 0 < Q ∧ 0 < R ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D : Tests (Fin (length M)),
      ∀ {S : Finset ℝ²} {T : Finset Line} {d r w : ℕ}
        {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {P : Finset (ℝ² × ℝ²)}, N ≤ d → H*d ≤ S.card → 0 < w → 0 < r → Q*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
        Ordered S T h v → Marked S T y → Q*P.card ≤ S.card^2 →
        C*(T.filter fun l => ¬ Wealth S T f h v y d H L J M D r w R P l).card < S.card^2 := by
  obtain ⟨H,L,K,hp,lp,kp,b⟩ := stock_frames (2*C) (by positivity)
  obtain ⟨R,rp,c⟩ := Shore.lift_busy (3*K) (2*C) (by positivity) (by positivity)
  refine ⟨H,L,3*K,R,hp,lp,by positivity,rp,?_⟩
  intro J jp
  obtain ⟨N,M,np,D,z⟩ := b J jp
  refine ⟨N,M,np,D,?_⟩
  intro S T d r w h v y f P dn sn wp pr lo cap g roles ord mk p
  obtain ⟨U,ut,A,i,m,busy,cost,_⟩ := Track.dense_restriction roles.physical (2*C)
  have all : ∀ l ∈ U, l ∈ four A := fun _ j => (m _ j).1
  have d' : 0 < 2*d := by omega
  have charge := triple_cost p (c d' cap g i all busy) (c wp cap g i all busy)
  have small : K*r ≤ d := (Nat.mul_le_mul_right _ (by omega : K ≤ 3*K)).trans lo
  have a := z (y := y) (v := v) dn sn pr small cap g (roles.restrict ut)
    (fun _ j => ord _ (ut j)) (fun _ j => mk _ (ut j))
    (P := P ∪ double A S h d w R) charge
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (wealth_loss roles ord mk ut m)) ?_
  rw [mul_add,Nat.mul_sub]
  simp only [mul_assoc 2] at a cost
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.triple_cost
#print axioms OrchardRoots.Frame.full_frames
