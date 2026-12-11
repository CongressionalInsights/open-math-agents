import Mathlib

/-! Accounting for an iteration that retains every original row. -/
namespace OrchardRoots.CutBudget
open Finset Real

/-- Elementwise relative entropy bound including a missing empirical cell. -/
theorem log_cost (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q)^2 ≤ p * (Real.log p - Real.log q) - p + q := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [Real.sq_sqrt hq.le]
  have a : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have b : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have l := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le] at l
  have h := mul_le_mul_of_nonneg_left l hp.le
  have e : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    rw [← mul_div_assoc, div_eq_iff a.ne']
    nlinarith [congrArg (fun t : ℝ => t * Real.sqrt q) (Real.sq_sqrt hp.le)]
  rw [mul_sub p (_ / Real.sqrt p) 1,e] at h
  nlinarith only [h, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]

variable {ι : Type*}

/-- A single projected cell discrepancy incurs a definite total cost. -/
theorem pair_cost (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (u : ∑ i ∈ s, p i = 1) (v : ∑ i ∈ s, q i = 1) {j : ι} (hj : j ∈ s) :
    (p j - q j)^2 / 4 ≤ ∑ i ∈ s, p i * (Real.log (p i) - Real.log (q i)) := by
  have pi : p j ≤ 1 := (single_le_sum hp hj).trans_eq u
  have qi : q j ≤ 1 := (single_le_sum (fun i hi => (hq i hi).le) hj).trans_eq v
  have bp : Real.sqrt (p j) ≤ 1 := by
    nlinarith [Real.sq_sqrt (hp j hj)]
  have bq : Real.sqrt (q j) ≤ 1 := by
    nlinarith [Real.sq_sqrt (hq j hj).le]
  have factor : p j - q j =
      (Real.sqrt (p j) - Real.sqrt (q j))*(Real.sqrt (p j) + Real.sqrt (q j)) := by
    nlinarith [Real.sq_sqrt (hp j hj),Real.sq_sqrt (hq j hj).le]
  have bound : (Real.sqrt (p j) + Real.sqrt (q j))^2 ≤ 4 := by
    nlinarith [Real.sqrt_nonneg (p j),Real.sqrt_nonneg (q j)]
  calc
    _ ≤ (Real.sqrt (p j) - Real.sqrt (q j))^2 := by
      rw [factor,mul_pow]
      linarith [mul_le_mul_of_nonneg_left bound (sq_nonneg (Real.sqrt (p j) - Real.sqrt (q j)))]
    _ ≤ ∑ i ∈ s, (Real.sqrt (p i) - Real.sqrt (q i))^2 :=
      single_le_sum (fun i _ => sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i))) hj
    _ ≤ ∑ i ∈ s, (p i * (Real.log (p i) - Real.log (q i)) - p i + q i) :=
      sum_le_sum (fun i hi => log_cost (p i) (q i) (hp i hi) (hq i hi))
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib,u,v]; ring

/-- Group a child sum by its projected pair. -/
theorem project_cost {α : Type*} [DecidableEq ι] (s : Finset α) (f : α → ι)
    (p : α → ℝ) (P q : ι → ℝ)
    (agg : ∀ b ∈ s.image f, ∑ a ∈ s with f a = b, p a = P b) :
    (∑ a ∈ s, p a * (Real.log (P (f a)) - Real.log (q (f a)))) =
    ∑ b ∈ s.image f, P b * (Real.log (P b) - Real.log (q b)) := by
  rw [← sum_fiberwise_of_maps_to (t := s.image f) (fun a ha => mem_image_of_mem f ha)]
  refine sum_congr rfl fun b hb => ?_
  rw [← agg b hb, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2, agg b hb]

/-- Exact pointwise decomposition. L is the log of the joint child
probability, s are log capacity fractions, t log pair probabilities. -/
theorem six_pairs (L a b c d : ℝ) (t : Fin 6 → ℝ) :
    (t 0 - (a+b)) + (t 1 - (a+c)) + (t 2 - (a+d)) +
    (t 3 - (b+c)) + (t 4 - (b+d)) + (t 5 - (c+d)) =
    6*(L - (a+b+c+d)/2) + ∑ i, (t i - L) := by
  simp [Fin.sum_univ_succ]
  ring

/-- The scalar
bound below is useful when one child has small mass. -/
theorem small_loss (p P : ℝ) (hp : 0 < p) (hP : P ≤ 1) (pp : p ≤ P) :
    p * (Real.log P - Real.log p) ≤ 2 * Real.sqrt p := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp))
  rw [Real.log_inv, Real.log_sqrt hp.le] at h
  have eq : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
    rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr hp).ne', ← pow_two, Real.sq_sqrt hp.le]
  have u := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, eq] at u
  have v := mul_le_mul_of_nonneg_left (Real.log_nonpos (hp.le.trans pp) hP) hp.le
  linarith

theorem sibling_loss (p P : ℝ) (hp : 0 < p) (hP : 0 < P) :
    p * (Real.log P - Real.log p) ≤ P-p := by
  have h := Real.log_le_sub_one_of_pos (div_pos hP hp)
  rw [Real.log_div hP.ne' hp.ne'] at h
  have u := mul_le_mul_of_nonneg_left h hp.le
  rwa [mul_sub p (P / p) 1, mul_div_cancel₀ _ hp.ne',mul_one] at u

/-- Summing the level inequalities, including stopped nodes with zero cost.
B is expected log inverse density. A charges the six missing-label costs. -/
theorem telescope (L : ℕ) (B A D : ℕ → ℝ)
    (step : ∀ t < L, D t ≤ 6*(B t - B (t+1)) + A t)
    (last : 0 ≤ B L) :
    (∑ t ∈ range L, D t) - 6*B 0 ≤ ∑ t ∈ range L, A t := by
  have h := sum_le_sum (s := range L) fun t ht => step t (mem_range.mp ht)
  rw [sum_add_distrib, ← mul_sum, sum_range_sub'] at h
  linarith

#print axioms log_cost
#print axioms pair_cost
#print axioms project_cost
#print axioms six_pairs
#print axioms small_loss
#print axioms sibling_loss
#print axioms telescope
end OrchardRoots.CutBudget
