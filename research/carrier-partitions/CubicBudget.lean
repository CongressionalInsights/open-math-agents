import Mathlib

namespace CubicBudget

/-- Excess chart memberships at a mark are paid for by ordered chart pairs. -/
theorem excess_sq (r : ℕ) :
    ((r-1 : ℕ) : ℝ)^2 ≤ (r : ℝ) * (r-1 : ℕ) := by
  cases r with
  | zero => simp
  | succ n =>
    simp
    nlinarith

theorem excess_budget {V : Type*} (P : Finset V) (x : V → ℝ) (t : ℝ)
    (ht : 0 ≤ t) (hs : ∑ p ∈ P, (x p)^2 ≤ 9*t^2) :
    ∑ p ∈ P, x p ≤ 3*t*Real.sqrt P.card := by
  have hc := sq_sum_le_card_mul_sum_sq (s := P) (f := x)
  have hp : (0:ℝ) ≤ P.card := by positivity
  have hs' := mul_le_mul_of_nonneg_left hs hp
  have hroot := Real.sq_sqrt hp
  have he : (3*t*Real.sqrt P.card)^2 = (P.card : ℝ)*(9*t^2) := by
    rw [mul_pow, hroot]
    ring
  have hnon : 0 ≤ 3*t*Real.sqrt P.card := by positivity
  nlinarith [sq_le_sq₀ (a := |∑ p ∈ P, x p|) (b := 3*t*Real.sqrt P.card)
    (abs_nonneg _) hnon, sq_abs (∑ p ∈ P, x p), le_abs_self (∑ p ∈ P, x p)]

/-- Convert a single dyadic incidence bound into a covered-carrier bound. -/
theorem level_square (s M B : ℝ) (hM : 0 < M) (hs : 0 ≤ s)
    (h : s*M ≤ B) : (M*s^2)*M ≤ B^2 := by
  have h0 : 0 ≤ s*M := mul_nonneg hs hM.le
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (le_trans h0 h))]

#print axioms excess_sq
#print axioms excess_budget
#print axioms level_square
end CubicBudget
