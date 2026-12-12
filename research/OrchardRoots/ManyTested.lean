import TestedFrame

/-!
# A uniform selection theorem for adjacent and opposite supporting lines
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

theorem tested_frames (C : ℕ) (cp : 0 < C) :
    ∃ H L Q : ℕ, 0 < H ∧ 0 < L ∧ 0 < Q ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D : Tests (Fin (length M)),
      ∀ {S : Finset ℝ²} {T : Finset Line} {d r : ℕ}
        {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {P : Finset (ℝ² × ℝ²)}, N ≤ d → H*d ≤ S.card → 0 < r → Q*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
        Ordered S T h v → Marked S T y → Q*P.card ≤ S.card^2 →
        C*(T.filter fun l => ¬ Center S T f h v y d H L J M D r P l).card < S.card^2 := by
  obtain ⟨H,L,K,hp,lp,kp,b⟩ := rich_frames C cp
  obtain ⟨A,ap,a⟩ := forbidden_bill K kp
  obtain ⟨B,bp,c⟩ := blocked_bill K kp
  refine ⟨H,L,A+B+ratio K,hp,lp,by omega,?_⟩
  intro J jp
  obtain ⟨N,M,np,D,z⟩ := b J jp
  refine ⟨N+A+B,M,by omega,D,?_⟩
  intro S T d r h v y f P dn sn rp lo cap g roles ord mk p
  have size : d ≤ S.card := (Nat.le_mul_of_pos_left d hp).trans sn
  have w := a (by omega : A ≤ d) (by omega) cap g roles ord
    ((Nat.mul_le_mul_right P.card (show A ≤ A+B+ratio K by omega)).trans p)
  have e := c (by omega : B ≤ d) (by omega) rp
    ((Nat.mul_le_mul_right r (show ratio K ≤ A+B+ratio K by omega)).trans lo)
    cap g roles.physical ord mk
    ((Nat.mul_le_mul_right P.card (show B ≤ A+B+ratio K by omega)).trans p)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card ?_))
    (z (by omega : N ≤ d) sn cap g roles ord mk e w)
  intro l i
  obtain ⟨j,no⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨j,fun t => no (center g ord mk roles t)⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.tested_frames
