import Mathlib

namespace GridTradeControl

/-- Weighted cancellation in the Gishboliner–Shapira grid equations. -/
theorem repeated_first_label {K : Type*} [Field K] (p q r u v w : K)
    (h₁ : p*(u-p) = q*(w-q)) (h₂ : q*(v-q) = r*(u-r))
    (h₃ : r*(w-r) = p*(v-p)) : p=q ∨ q=r ∨ r=p := by
  have h : (p-q)*(q-r)*(r-p) = 0 := by
    linear_combination -r*h₁ - p*h₂ - q*h₃
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

end GridTradeControl
