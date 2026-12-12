import FewVetoes

/-!
# Uniformly few rejections at all but a small number of centers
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

theorem rare_vetoes (C K : ℕ) (cp : 0 < C) (kp : 0 < K) :
    ∃ N I : ℕ, 0 < N ∧ 0 < I ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²},
        N ≤ d → d ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        Roles S T f → Ordered S T h v → Marked S T y →
        (∀ p q z, I*(Λ p q z).card ≤ d) →
        C*(T.filter fun l => d^2 ≤ K*(costs S T f h v y d (veto Λ) l).card).card < S.card^2 := by
  obtain ⟨N,H,np,hp,t⟩ := thin_tests C K cp
  have a : 0 < scaleCost (2*C)*K := by unfold scaleCost;positivity
  obtain ⟨M,_,b⟩ := veto_small _ H a hp
  refine ⟨N+M,price (scaleCost (2*C)*K) H,by omega,?_,?_⟩
  · exact Nat.mul_pos (Nat.mul_pos (by decide) a) (by positivity)
  intro S T d v h y f Λ dn ds cap g roles ord m count
  exact t (by omega : N ≤ d) ds cap g roles ord m (veto_increases S Λ)
    (fun _ i hi => b (by omega : M ≤ d) cap roles.unique i hi count)

def Selected (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (d r w R : ℕ)
    (P : Finset (ℝ² × ℝ²)) (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) (u : Line × Line) :=
  Full S G f h v y d r w R P u ∧ ¬ veto Λ (marks S G f u) (read f u)

def Choice (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d H L J M : ℕ) (D : Tests (Fin (length M))) (r w R : ℕ)
    (P : Finset (ℝ² × ℝ²)) (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) (l : Line) :=
  ∃ G W, Locale S T G W h v y d H ∧ Reading W J M D ∧ l ∈ G ∧
    d^2 ≤ L*(G.filter fun k => Selected S G f h v y d r w R P Λ (l,k)).card

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.rare_vetoes
