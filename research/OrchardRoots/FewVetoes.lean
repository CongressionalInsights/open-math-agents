import CountVetoes

/-!
# Short lists are allowed to grow linearly with the width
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
open Menelaus (badPairs)
variable {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²} {α₀ β₀ γ₀ : ℝ²}

def price (K H : ℕ) := 1024*K*(H^3+H^4)

lemma veto_small (K H : ℕ) (kp : 0 < K) (hp : 0 < H) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S W : Finset ℝ²} {T : Finset Line} {f : Line → Fin 4 → ℝ²}
        {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²} {d : ℕ},
      N ≤ d → NonCollinearFor 5 (S : Set ℝ²) → Unique T f → W ⊆ S → W.card ≤ H*d →
      (∀ p q z, price K H*(Λ p q z).card ≤ d) →
      K*(markedIn W T f (veto Λ)).card < d^4 := by
  let J := price K H
  have jp : 0 < J := by unfold J price;positivity
  obtain ⟨N,a⟩ := Menelaus.transversal_sparse 4 J (by decide) jp
  refine ⟨N+1,by omega,?_⟩
  intro S W T f Λ d dn cap g sub size b
  have u (p q z) : (Λ p q z).card ≤ d/J :=
    (Nat.le_div_iff_mul_le jp).mpr (by rw [mul_comm];exact b ..)
  have y (p) : (badPairs (W.image chart) (chart p)).card ≤ (H*d)^2/J := by
    rw [Nat.le_div_iff_mul_le jp,mul_comm]
    exact (a (H*d) (le_trans (by omega : N ≤ d) (Nat.le_mul_of_pos_left _ hp))
      _ (card_image_le.trans size) (Motion.capped_of_green (cap_chart cap sub)) (chart p)).le
  have i := all_vetoes W T f Λ (fun _ p => extra_count g p u) (fun _ p => cut_count g p y)
  have e : 1024*K*(W.card^3*(d/J)) ≤ d^4 := by
    calc
      _ ≤ 1024*K*((H*d)^3*(d/J)) := by gcongr
      _ = 1024*K*H^3*(d/J)*d^3 := by ring
      _ ≤ J*(d/J)*d^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
      _ ≤ d*d^3 := Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
      _ = d^4 := by ring
  have c : 1024*K*(W.card^2*((H*d)^2/J)) ≤ d^4 := by
    calc
      _ ≤ 1024*K*((H*d)^2*((H*d)^2/J)) := by gcongr
      _ = (1024*K*H^2*((H*d)^2/J)) * d^2 := by ring
      _ ≤ d^4 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < H^2 by positivity)
        calc
          _ = 1024*K*H^4*((H*d)^2/J)*d^2 := by ring
          _ ≤ J*((H*d)^2/J)*d^2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
          _ ≤ (H*d)^2*d^2 := Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
          _ = _ := by ring
  have pos : 0 < d^4 := pow_pos (by omega) _
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ i) ?_
  rw [mul_left_comm K 256,mul_add K]
  rw [mul_assoc 1024] at e c
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.veto_small
