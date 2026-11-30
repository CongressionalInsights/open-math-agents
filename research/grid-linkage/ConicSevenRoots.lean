import CubicExchange

namespace ConicSevenRoots

open CubicExchange Polynomial

variable {K : Type*} [Field K]

/-- The homogeneous parametrization of the conic X² = YZ. -/
def point (s t : K) : Triple K := ⟨s*t,s^2,t^2⟩

/-- Restriction on the parameter chart [u:1], collected by degree. -/
noncomputable def restriction (h : CubicExchange.Cubic K) : K[X] :=
  C h.lead + C h.xRow.x * X + C (h.xRow.y+h.yRow.x) * X^2 +
  C (h.xRow.z+h.mixed.z) * X^3 + C (h.yRow.y+h.mixed.x) * X^4 +
  C h.mixed.y * X^5 + C h.yRow.z * X^6

theorem restriction_eval (h : CubicExchange.Cubic K) (u : K) :
    (restriction h).eval u = CubicExchange.eval h (point u 1) := by
  simp [restriction,CubicExchange.eval,binary,linear,point]
  ring

private theorem degree_six (h : CubicExchange.Cubic K) :
    (restriction h).natDegree ≤ 6 := by
  unfold restriction
  compute_degree

private theorem infinity_value (h : CubicExchange.Cubic K) :
    CubicExchange.eval h (point 1 0) = h.yRow.z := by
  simp [CubicExchange.eval,binary,linear,point]

/-- Seven finite parameter roots, or six finite roots and the missing
projective position [1:0]. In the latter case the degree-six term vanishes. -/
theorem restriction_zero (h : CubicExchange.Cubic K) (S : Finset K)
    (hz : ∀ u ∈ S, CubicExchange.eval h (point u 1) = 0)
    (count : 7 ≤ S.card ∨ (6 ≤ S.card ∧ CubicExchange.eval h (point 1 0) = 0)) :
    restriction h = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
  · intro u hu
    rw [restriction_eval, hz u hu]
  · rcases count with seven | ⟨six,inf⟩
    · have := degree_six h
      omega
    · rw [infinity_value] at inf
      have hd : (restriction h).natDegree ≤ 5 := by
        unfold restriction
        rw [inf]
        simp only [map_zero,zero_mul,add_zero]
        compute_degree
      omega

end ConicSevenRoots
