import LastStep

/-!
# Iterating one uniform list at most a fixed number of times
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}


def run (D : Tests (Fin r)) (k : ℕ) (Y : Finset ℝ²) := (step D)^[k] Y

lemma run_next (D : Tests (Fin r)) (k : ℕ) (Y : Finset ℝ²) :
    run D (k+1) Y = step D (run D k Y) := Function.iterate_succ_apply' .. 

lemma keep (D : Tests (Fin r)) (i : ℕ) (Y : Finset ℝ²) : Y ⊆ run D i Y := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih =>
    rw [run_next]
    exact ih.trans (Gap.keep ..)

lemma run_mono (D : Tests (Fin r)) (i : ℕ) : Monotone (run D i) := by
  induction i with
  | zero => exact monotone_id
  | succ i ih =>
    intro A B e
    rw [run_next,run_next]
    exact Gap.step_mono D (ih e)

lemma run_cost (D : Tests (Fin r)) (i : ℕ) (y : Y.card ≤ n) :
    (run D i Y).card ≤ (cost D)^[i] n := by
  induction i with
  | zero => exact y
  | succ i ih =>
    rw [run_next, Function.iterate_succ_apply']
    exact Gap.step_count D ih

lemma run_gain (reg : Works L t D) (lp : 0 < L) (sz : L*t ≤ B.card)
    (u : Piece S T m R B U) (cap : NonCollinearFor 5 (B : Set ℝ²))
    (c : L = rounds R H) (a : 2*R ≤ L) (y : Y ⊆ B) (lo : B.card ≤ H*Y.card)
    (i : ℕ) (fail : ¬ B ⊆ run D i Y) :
    i*B.card ≤ L*(B ∩ run D i Y).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    let X := B ∩ run D i Y
    have sub : Y ⊆ X := subset_inter y (keep ..)
    have hold : X ⊆ run D i Y := inter_subset_right
    have still : ¬B ⊆ run D i Y := fun h => fail (h.trans (by rw [run_next];exact Gap.keep ..))
    have p : i*B.card ≤ L*X.card := ih still
    have ok : B.card ≤ H*X.card := lo.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have next : step D X ⊆ run D (i+1) Y := by rw [run_next]; exact Gap.step_mono D hold
    have gr := (progress reg lp sz u cap c a (show X ⊆ B from inter_subset_left) ok).resolve_left
      (fun h => fail (h.trans next))
    have d : Disjoint X ((B \ X) ∩ step D X) := by
      exact disjoint_left.mpr fun _ l e => (mem_sdiff.mp (mem_inter.mp e).1).2 l
    have joined : X ∪ ((B \ X) ∩ step D X) ⊆ B ∩ run D (i+1) Y :=
      union_subset (subset_inter inter_subset_left ((Gap.keep D X).trans next))
        (inter_subset_inter sdiff_subset next)
    have cost := Nat.mul_le_mul_left L (card_le_card joined)
    rw [card_union_of_disjoint d,mul_add] at cost
    rw [Nat.succ_mul]
    exact (Nat.add_le_add p gr).trans cost

theorem recover_all (reg : Works L t D) (lp : 0 < L) (sz : L*t ≤ B.card)
    (u : Piece S T m R B U) (cap : NonCollinearFor 5 (B : Set ℝ²))
    (c : L = rounds R H) (a : 2*R ≤ L) (y : Y ⊆ B) (lo : B.card ≤ H*Y.card) :
    B ⊆ run D L Y := by
  by_contra no
  have h := Nat.le_of_mul_le_mul_left (run_gain reg lp sz u cap c a y lo L no) lp
  exact no ((eq_of_subset_of_card_le inter_subset_left h).ge.trans inter_subset_right)

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.run_mono
#print axioms OrchardRoots.Broad.run_cost
#print axioms OrchardRoots.Broad.recover_all
