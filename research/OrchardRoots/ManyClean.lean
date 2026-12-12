import CleanEdges

/-!
# Require the chosen point exclusions also along each individual line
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

theorem stock_frames (C : ℕ) (cp : 0 < C) :
    ∃ H L Q : ℕ, 0 < H ∧ 0 < L ∧ 0 < Q ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D : Tests (Fin (length M)),
      ∀ {S : Finset ℝ²} {T : Finset Line} {d r : ℕ}
        {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {P : Finset (ℝ² × ℝ²)}, N ≤ d → H*d ≤ S.card → 0 < r → Q*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
        Ordered S T h v → Marked S T y → Q*P.card ≤ S.card^2 →
        C*(T.filter fun l => ¬ Stock S T f h v y d H L J M D r P l).card < S.card^2 := by
  obtain ⟨H,L,K,hp,lp,kp,b⟩ := tested_frames (2*C) (by positivity)
  refine ⟨H,L,K+2*C,hp,lp,by omega,?_⟩
  intro J jp
  obtain ⟨N,M,np,D,z⟩ := b J jp
  refine ⟨N,M,np,D,?_⟩
  intro S T d r h v y f P dn sn rp lo cap g roles ord mk p
  rw [add_mul,mul_assoc 2] at p
  have e : T \ shadow P ⊆ T := sdiff_subset
  have a := z (y := y) (v := v) dn sn rp ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans lo)
    cap g (roles.restrict e) (fun _ i => ord _ (e i)) (fun _ i => mk _ (e i))
    (P := P) (by omega)
  rw [mul_assoc 2] at a
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (stock_loss roles)) ?_
  rw [mul_add]
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.stock_frames
