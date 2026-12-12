import OppositeMarks

/-!
# Closing a finite set under one fixed algebraic list
-/

namespace OrchardRoots.Gap
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Listed Uniform Reads Rectangle near rate)
open History (position position_mono position_inj position_lt)
variable {g d i f : ℕ} {F : Tests (Fin i)} {H Y Z : Finset ℝ²} {q : ℝ²}

lemma finite_set (D : Tests (Fin r)) (B : Finset ℝ²) :
    {q | Listed D B q}.Finite := by
  by_contra inf
  obtain ⟨R,e,c⟩ := Set.Infinite.exists_subset_card_eq inf
    ((2*B.card)^r*(Freeze.degree D)^2+1)
  have bound := Window.few_listed D B R (fun _ m => e m)
  omega

def step (D : Tests (Fin r)) (B : Finset ℝ²) :=
  B ∪ (finite_set D B).toFinset

lemma mem_step : q ∈ step D B ↔ q ∈ B ∨ Listed D B q := by
  rw [step,mem_union,Set.Finite.mem_toFinset]
  rfl

lemma keep (D : Tests (Fin r)) (B : Finset ℝ²) : B ⊆ step D B := subset_union_left

lemma step_mono (D : Tests (Fin r)) : Monotone (step D) := by
  intro A B sub q e
  rcases mem_step.mp e with w|w
  · exact keep _ _ (sub w)
  exact mem_step.mpr (Or.inr (w.mono sub))

def cost (D : Tests (Fin r)) (n : ℕ) := n + (2*n)^r*(Freeze.degree D)^2

lemma cost_mono (D : Tests (Fin r)) : Monotone (cost D) := by
  intro a b h
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ h) _))

lemma step_count (D : Tests (Fin r)) {n : ℕ} (e : B.card ≤ n) :
    (step D B).card ≤ cost D n := by
  refine le_trans ?_ (cost_mono D e)
  refine (card_union_le ..).trans (Nat.add_le_add le_rfl (Window.few_listed D B _ ?_))
  exact fun _ k => (finite_set D B).mem_toFinset.mp k

def menu (D : Tests (Fin r)) (F : Tests (Fin i)) (B : Finset ℝ²) :=
  step D (step F (step D B))

lemma menu_count (D : Tests (Fin r)) (F : Tests (Fin i)) {n : ℕ} (e : B.card ≤ n) :
    (menu D F B).card ≤ cost D (cost F (cost D n)) :=
  step_count D (step_count F (step_count D e))

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.finite_set
#print axioms OrchardRoots.Gap.menu_count
