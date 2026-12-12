import SixteenMarks

/-!
# Many exceptional centers share a small pool at triple width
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
abbrev Quad := Fin 4 → ℝ²
abbrev Ban := Finset ℝ² → Quad → Prop
variable {Y : Ban} {B₀ U₀ : Finset Line} {c₀ : Line}

theorem dense_pool (C : ℕ) (cp : 0 < C) :
    ∃ N H : ℕ, 0 < N ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, N ≤ d → d ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y → S.card^2 ≤ C*T.card →
        ∃ W ⊆ S, W.card ≤ H*d ∧ ∃ U ⊆ T, d^2 ≤ scaleCost (2*C)*U.card ∧
          ∀ l ∈ U, pool S h v y (2*d) l ⊆ W := by
  obtain ⟨M,H,_,hp,b⟩ := Flow.few_large (2*C) (by positivity)
  refine ⟨M+26,H*3,by omega,by positivity,?_⟩
  intro S T d v h y dn sn cap g sub ord m den
  let Z := T.filter fun l => H*(3*d) < (pool S h v y (3*d) l).card
  have cost : 2*C*Z.card ≤ S.card^2 :=
    b (by omega) (by omega) cap g sub ord m
  let V := T \ Z
  have mass : S.card^2 ≤ 2*C*V.card := by
    have a : T.card = V.card+Z.card := (card_sdiff_add_card_eq_card (filter_subset ..)).symm
    have y := Nat.mul_le_mul_left 2 den
    rw [←mul_assoc,a,mul_add] at y
    omega
  have vt : V ⊆ T := sdiff_subset
  have marked : Marked S V y := fun _ i => m _ (vt i)
  obtain ⟨l,i,a⟩ := Flow.center g cap (fun j e => sub _ (vt e)) marked mass
    (by omega : 26 ≤ d) sn v
  obtain ⟨el,z⟩ := mem_sdiff.mp i
  refine ⟨pool S h v y (3*d) l,filter_subset ..,?_,_,(filter_subset ..).trans vt,a,?_⟩
  · rw [mul_assoc]
    exact le_of_not_gt fun n => z (mem_filter.mpr ⟨el,n⟩)
  intro k e
  exact Glass.visible_mono (mem_filter.mp e).2 (show d+2*d ≤ 3*d by omega)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.dense_pool
