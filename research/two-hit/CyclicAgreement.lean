import Mathlib

namespace CyclicAgreement
open Finset

/-- A pointwise affine lower bound for the chance of keeping a triple
when choosing one representative in each occupied bin of each role. -/
theorem bin_survival (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (7 - ((a+b+c : ℕ) : ℝ))/8 ≤ 1 / ((a:ℝ)*b*c) := by
  by_cases h : a+b+c ≥ 7
  · have hh : (7:ℝ) ≤ (a+b+c : ℕ) := by exact_mod_cast h
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)).trans (by positivity)
  · have key : (7 - (a+b+c))*(a*b*c) ≤ 8 := by
      have h₁ : a ≤ 4 := by omega
      have h₂ : b ≤ 4 := by omega
      have h₃ : c ≤ 4 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
    have small : a+b+c ≤ 7 := by omega
    have castKey : ((7:ℝ) - ((a+b+c : ℕ):ℝ))*((a:ℝ)*b*c) ≤ 8 := by
      exact_mod_cast key
    apply (le_div_iff₀ (by positivity : (0:ℝ) < a*b*c)).mpr
    linarith

/-- The bucket floor(nx) modulo n is unchanged by reducing x modulo one.
The one carry left in an additive triple can be absorbed in its third label. -/
theorem bucket_carry (n : ℕ) (x y : ℝ) :
    let bucket := fun v : ℝ => (⌊(n:ℝ)*v⌋ : ZMod n)
    bucket x + bucket y = bucket (x+y) ∨ bucket x + bucket y + 1 = bucket (x+y) := by
  intro bucket
  have lo := Int.le_floor_add ((n:ℝ)*x) ((n:ℝ)*y)
  have hi := Int.le_floor_add_floor ((n:ℝ)*x) ((n:ℝ)*y)
  rw [← mul_add] at lo hi
  have h : ⌊(n:ℝ)*x⌋ + ⌊(n:ℝ)*y⌋ = ⌊(n:ℝ)*(x+y)⌋ ∨
      ⌊(n:ℝ)*x⌋ + ⌊(n:ℝ)*y⌋ + 1 = ⌊(n:ℝ)*(x+y)⌋ := by omega
  rcases h with h|h
  · left; simpa only [bucket, Int.cast_add] using congrArg (fun z : ℤ => (z : ZMod n)) h
  · right; simpa only [bucket, Int.cast_add, Int.cast_one] using congrArg (fun z : ℤ => (z : ZMod n)) h

/-- Counting the savings from the two designated rows. Each retained
exceptional cell on an incorrect diagonal costs a deletion elsewhere,
except on the listed diagonals with no ordinary cell. -/
theorem diagonal_savings {I : Type*} [DecidableEq I] (indices : Finset I) (kept other : I → ℕ)
    (free : Finset I) (cost : ∀ i ∈ indices, kept i ≤ other i + if i ∈ free then 1 else 0)
    (few : free.card ≤ 2) :
    ∑ i ∈ indices, kept i ≤ (∑ i ∈ indices, other i) + 2 := by
  classical
  have h := sum_le_sum cost
  rw [sum_add_distrib] at h
  have cap : (∑ i ∈ indices, if i ∈ free then 1 else 0) ≤ 2 := by
    rw [sum_boole]
    exact (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans few
  omega

#print axioms bin_survival
#print axioms bucket_carry
#print axioms diagonal_savings
end CyclicAgreement
