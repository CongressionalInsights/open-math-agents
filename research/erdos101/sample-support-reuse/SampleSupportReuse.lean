import Mathlib

namespace SampleSupportReuse

/-- Count marked samples when every member of a family has a given capacity. -/
theorem sample_capacity {ι : Type*} (family : Finset ι) (count : ι → ℕ)
    (cap : ℕ) (h : ∀ x ∈ family, count x ≤ cap) :
    (∑ x ∈ family, count x) ≤ family.card * cap := by
  simpa using (Finset.sum_le_sum h : (∑ x ∈ family, count x) ≤ ∑ _x ∈ family, cap)

/-- Starting on the conic and using three more conic choices permits one ambient choice. -/
theorem one_exceptional_edge {m n : ℕ} (h : m ≤ n) :
    m^5 ≤ n*m^4 := by
  calc
    m^5 = m*m^4 := by ring
    _ ≤ n*m^4 := Nat.mul_le_mul_right (m^4) h

/-- The cubic part of the rich-sample estimate drops below the sample scale. -/
theorem cubic_sample_threshold {κ ε : ℝ} (loss : ε < 31*κ/2) :
    9+ε-(31/2:ℝ)*(8/31+κ)<5 := by linarith

/-- The shared-conic estimate has its own, smaller critical exponent. -/
theorem conic_sample_threshold {κ ε : ℝ} (loss : ε < 13*κ/2) :
    6+ε-(13/2:ℝ)*(2/13+κ)<5 := by linarith

theorem distinct_fit_exponent (κ : ℝ) :
    5*(1-(8/31+κ))=115/31-5*κ := by ring

/-- The two opposite-bank pivot pairs recover the same ordered four marks. -/
theorem reverse_stations (a b : ℝ) :
    let u := -5*a+6*b
    let v := -10*a+11*b
    2*u-v=b ∧ (11*u-6*v)/5=a := by dsimp; constructor <;> ring

/-- When four-cycle counts are charged only to deleted edges, cubic-in-density
is the per-edge cost corresponding to a quartic-in-density count of squares. -/
theorem square_deletion_budget {ρ n c : ℝ} :
    (ρ*n^2)*(c*ρ^3*n^2)=c*ρ^4*n^4 := by ring

/-- Independent columns rule out a common zero across all probe rows. -/
theorem probe_rows_separate {r s : ℕ} (a : Matrix (Fin r) (Fin s) ℝ)
    (b : Matrix (Fin s) (Fin r) ℝ) (leftInverse : b*a=1)
    (z : Fin s → ℝ) (vanishes : a.mulVec z=0) : z=0 := by
  have h := congrArg (fun v => b.mulVec v) vanishes
  simpa [Matrix.mulVec_mulVec, leftInverse] using h

/-- Nonzero homogeneous coordinates of both original points give a nonzero
tensor, including when the two points coincide. -/
theorem coefficient_tensor_ne_zero {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) : (fun p : ι × κ => x p.1*y p.2) ≠ 0 := by
  by_contra h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hx (funext he)
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! he
    exact hy (funext he)
  exact (mul_ne_zero hi hj) (congrFun h (i,j))

end SampleSupportReuse
