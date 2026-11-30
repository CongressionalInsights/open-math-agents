import Mathlib

namespace WitnessElimination

/-- On the carrier through the observed root 0, two calibrated conics
with nonzero leading coefficients have the same residual affine root
exactly when their residual linear factors have zero resultant. -/
theorem residual_root_agreement {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (∃ t : ℝ, a+b*t=0 ∧ c+d*t=0) ↔ a*d=b*c := by
  constructor
  · rintro ⟨t, h, k⟩
    linear_combination d*h - b*k
  · intro h
    refine ⟨-a/b, ?_, ?_⟩
    · field_simp
      <;> ring
    · field_simp
      <;> linarith

/-- After substituting b=y-m*u, vanishing derivative of the transported
polynomial makes the whole rule a function of the original mark. -/
theorem rule_descends_to_marks (rule : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ x y : ℝ, ∃ p : Polynomial ℝ, p.derivative = 0 ∧
      ∀ m : ℝ, p.eval m = rule m (y-m*x) x) (m b x : ℝ) :
    rule m b x = rule 0 (b+m*x) x := by
  obtain ⟨p, hp, he⟩ := h x (b+m*x)
  have hval : p.eval m = p.eval 0 := by rw [Polynomial.eq_C_of_derivative_eq_zero hp]; simp
  simpa using (he m).symm.trans (hval.trans (he 0))

/-- At a simple selected mark, the slope and intercept derivatives of the
dual line product recover its abscissa. The univariate polynomials are
the two restrictions of the remaining product through the same node. -/
theorem polar_at_unique_mark (x : ℝ) (u v : Polynomial ℝ)
    (h : u.eval 0 = v.eval 0) (hv : v.eval 0 ≠ 0) :
    (((Polynomial.C x * Polynomial.X) * u).derivative.eval 0) /
      ((Polynomial.X * v).derivative.eval 0) = x := by
  simp [Polynomial.derivative_mul, h, hv]

/-- Per-root line multiplicity is bounded by both conic-fiber sizes.
Their product summed over the roots is the incidence budget. -/
theorem split_fiber_second_moment {ι : Type*} (roots : Finset ι)
    (lines row col : ι → ℕ) (n : ℕ) (hc : roots.card ≤ n)
    (hr : ∀ i ∈ roots, lines i ≤ row i) (hs : ∀ i ∈ roots, lines i ≤ col i)
    (budget : (∑ i ∈ roots, row i * col i) ≤ 4*n^2) :
    (∑ i ∈ roots, lines i)^2 ≤ 4*n^3 := by
  have hsum : (∑ i ∈ roots, (lines i)^2) ≤ ∑ i ∈ roots, row i * col i := by
    exact Finset.sum_le_sum (fun i hi => by
      simpa [pow_two] using Nat.mul_le_mul (hr i hi) (hs i hi))
  calc
    _ ≤ roots.card * ∑ i ∈ roots, (lines i)^2 := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) roots 1 lines)
    _ ≤ n*(4*n^2) := Nat.mul_le_mul hc (hsum.trans budget)
    _ = _ := by ring

end WitnessElimination
