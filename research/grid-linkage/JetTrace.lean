import Mathlib

namespace JetTrace

/-- At an s-fold node the other dual factors contribute only their value
at the node to the first nonzero Taylor coefficient. -/
theorem leading_local_coefficient {R : Type*} [CommRing R] (s : ℕ) (localFactor : R)
    (other : Polynomial R) :
    ((Polynomial.X ^ s) * (Polynomial.C localFactor * other)).coeff s =
      localFactor * other.coeff 0 := by
  simpa using Polynomial.coeff_X_pow_mul (Polynomial.C localFactor * other) s 0

/-- Column factors exposed by a constant change of basis at a rank drop
give the corresponding power of the local parameter in the determinant. -/
theorem determinant_local_factors {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (t : R) (orders : ι → ℕ) (a : Matrix ι ι R) :
    t ^ (∑ i, orders i) ∣
      (Matrix.of fun i j => t ^ orders j * a i j).det := by
  rw [Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- If every specialization loses d-j degrees, the weighted incidence
bound prevents any degree loss above the stated threshold. -/
theorem no_excess_pole_degree (m d j b : ℕ)
    (budget : m * (d-j) ≤ b*d) (many : b*(j+1) < m) : d ≤ j := by
  by_contra! h
  have hpos : 0 < d-j := by omega
  have hdiff : d = j + (d-j) := by omega
  have hj : j ≤ j*(d-j) := by
    simpa using Nat.mul_le_mul_left j (show 1 ≤ d-j by omega)
  have hdeg : d ≤ (j+1)*(d-j) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlt := Nat.mul_lt_mul_of_pos_right many hpos
  have hbound : b*d ≤ b*(j+1)*(d-j) := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left b hdeg
  omega

/-- Cross-multiplied logarithmic derivative for the three marked roots
of the cusp section. The identity also holds at a pole. -/
theorem cubic_trace (a b c t m q : ℝ) (hs : a+b+c=0)
    (hp : a*b+a*c+b*c = -m) (hq : a*b*c=q) :
    ((t-b)*(t-c)+(t-a)*(t-c)+(t-a)*(t-b) = 3*t^2-m) ∧
      (t-a)*(t-b)*(t-c) = t^3-m*t-q := by
  constructor
  · linear_combination (-2*t)*hs + hp
  · linear_combination (-t^2)*hs + t*hp - hq

end JetTrace
