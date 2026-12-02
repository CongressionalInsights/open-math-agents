import Mathlib

/-! A local relation matrix certifies a nonzero vector of quadratic coefficients. -/

namespace DesignatedQuadraticRank

/-- The rows of R are relations supported on U. The columns of E may
be the six degree-at-most-two monomials evaluated on U. -/
theorem coefficient_witness {I U : Type*} [Fintype I] [Fintype U]
    (R : Matrix I U ℝ) (E : Matrix U (Fin 6) ℝ)
    (relations : R * E = 0) (supported : Fintype.card U ≤ R.rank + 5) :
    ∃ c : Fin 6 → ℝ, c ≠ 0 ∧ E.mulVec c = 0 := by
  classical
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero relations
  have he : E.rank ≤ 5 := by omega
  by_contra! h
  have hk : LinearMap.ker E.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    by_contra hn
    exact h c hn hc
  have hdim := E.mulVecLin.finrank_range_add_finrank_ker
  rw [hk] at hdim
  have h6 : E.rank = 6 := by
    simpa [Matrix.rank, Module.finrank_pi] using hdim
  omega

end DesignatedQuadraticRank
