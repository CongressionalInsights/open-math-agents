import ThinTests

/-!
# A sparse test on every bounded pool rejects few partners at most centers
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
open OrchardRoots.Flow (pool scaleCost)
variable {Y : Ban} {B₀ U₀ : Finset Line} {c₀ : Line} {x : Quad}

theorem thin_tests (C K : ℕ) (cp : 0 < C) :
    ∃ N H : ℕ, 0 < N ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²} {Y : Ban},
        N ≤ d → d ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        Roles S T f → Ordered S T h v → Marked S T y → Increasing S Y →
        (∀ W ⊆ S, W.card ≤ H*d → scaleCost (2*C)*K*(markedIn W T f Y).card < d^4) →
        C*(T.filter fun l => d^2 ≤ K*(costs S T f h v y d Y l).card).card < S.card^2 := by
  obtain ⟨N,H,np,hp,find⟩ := dense_pool C cp
  refine ⟨N,H,np,hp,?_⟩
  intro S T d v h y f Y dn ds cap a g ord m up small
  let V := T.filter fun l => d^2 ≤ K*(costs S T f h v y d Y l).card
  have vt : V ⊆ T := filter_subset ..
  by_contra! dense
  obtain ⟨W,ws,b,U,uv,z,t⟩ := find (v := v) (y := y) dn ds cap a (g.restrict vt).physical
    (fun _ i => ord _ (vt i)) (fun _ i => m _ (vt i)) dense
  have cost := total_cost g ord m up ws (uv.trans vt) t
  have y' : U.card*d^2 ≤ ∑ l ∈ U, K*(costs S T f h v y d Y l).card := by
    rw [←smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun _ i => (mem_filter.mp (uv i)).2
  rw [←mul_sum] at y'
  apply (small W ws b).not_ge
  calc
    _ = d^2*d^2 := by ring
    _ ≤ scaleCost (2*C)*U.card*d^2 := Nat.mul_le_mul_right _ z
    _ ≤ scaleCost (2*C)*(K*(markedIn W T f Y).card) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (y'.trans (Nat.mul_le_mul_left K cost))
    _ = _ := (mul_assoc ..).symm

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.thin_tests
