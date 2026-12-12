import SweepBoxes

/-!
# Monitoring a moving rank and a position in a pencil at the same time
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open Sweep

variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {z : P → ℕ → ℕ} {m n k i j : ℕ}

def Meter (A : Finset P) (z : P → ℕ → ℕ) := ∀ p ∈ A, Monotone (z p) ∧ ∀ i, z p i ≤ A.card

def progress (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (p : P) (i : ℕ) :=
  z p i + cost (fun a => rank A f a p) i

def period (A : Finset P) (f : ℕ → P → ℝ) (z : P → ℕ → ℕ) (m : ℕ) (p : P) (i : ℕ) :=
  progress A f z p i / m

lemma variation (g : ℕ → ℕ) (l : i ≤ j) :
    cost g i + Nat.dist (g i) (g j) ≤ cost g j := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [show cost g (j+1) = cost g j + Nat.dist (g j) (g (j+1)) from sum_range_succ ..]
    unfold Nat.dist at *
    omega

lemma advance {p : P} (ok : Meter A z) (hp : p ∈ A) (l : i ≤ j) :
    progress A f z p i + (z p j-z p i) + Nat.dist (rank A f i p) (rank A f j p)
      ≤ progress A f z p j := by
  have a := variation (fun a => rank A f a p) l
  have b := (ok p hp).1 l
  unfold progress
  omega

lemma period_mono {p : P} (ok : Meter A z) (hp : p ∈ A) :
    Monotone (period A f z m p) := by
  intro i j l
  exact Nat.div_le_div_right (by have := advance (f := f) ok hp l;omega)

lemma period_le {p : P} (ok : Meter A z) (hp : p ∈ A) (s : Once f) :
    period A f z m p i ≤ 2*A.card/m := by
  unfold period progress
  exact Nat.div_le_div_right ((Nat.add_le_add ((ok p hp).2 i) (rank_cost s A p i)).trans_eq
    (two_mul _).symm)

lemma small_distance (mp : 0 < m) {a b : ℕ} (e : a/m = b/m) : b < a+m := by
  have x := Nat.lt_mul_div_succ b mp
  rw [←e,mul_add,mul_one] at x
  exact x.trans_le (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma same_period {p : P} (ok : Meter A z) (hp : p ∈ A) (mp : 0 < m)
    (l : i ≤ j) (e : period A f z m p i = period A f z m p j) :
    z p j < z p i + m ∧ Nat.dist (rank A f i p) (rank A f j p) < m := by
  have h := advance (f := f) ok hp l
  unfold period at e
  have g := small_distance mp e
  omega

lemma consecutive_bands {p : P} (ok : Meter A z) (hp : p ∈ A) (mp : 0 < m)
    (e : period A f z m p i = period A f z m p j) :
    rank A f i p / m ≤ rank A f j p / m + 1 := by
  have low : Nat.dist (rank A f i p) (rank A f j p) < m := by
    rcases le_total i j with l|l
    · exact (same_period ok hp mp l e).2
    rw [Nat.dist_comm]
    exact (same_period ok hp mp l e.symm).2
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul mp,mul_comm _ m,Nat.mul_succ]
  have h := Nat.lt_mul_div_succ (rank A f j p) mp
  unfold Nat.dist at low
  omega

end
end OrchardRoots.History

#print axioms OrchardRoots.History.same_period
#print axioms OrchardRoots.History.consecutive_bands
