import Mathlib

/-! Algebra on one coplanar row after choosing the first unit direction
as (1,0). The other three unit directions are (a,b), (c,d), (s,t).
All repeated directions are allowed. -/
namespace OrchardRoots.Frame

def pairSum (a b c d s t : ℝ) : ℝ :=
  a^2 + c^2 + s^2 + (a*c+b*d)^2 + (a*s+b*t)^2 + (c*s+d*t)^2

/-- Exact defect above the lower bound of two for the six pairs. -/
theorem defect {a b c d s t : ℝ} (u : a^2+b^2=1) (v : c^2+d^2=1) (w : s^2+t^2=1) :
    pairSum a b c d s t - 2 =
      (a^2+c^2+s^2-1)^2 + (a*b+c*d+s*t)^2 := by
  unfold pairSum
  linear_combination
    (d^2+t^2-a^2) * u + (1-a^2+t^2-c^2) * v + (2-a^2-c^2-s^2) * w

theorem tight {a b c d s t : ℝ} (u : a^2+b^2=1) (v : c^2+d^2=1) (w : s^2+t^2=1)
    (h : pairSum a b c d s t = 2) :
    a^2+c^2+s^2 = 1 ∧ a*b+c*d+s*t = 0 := by
  have eq := defect u v w
  rw [h,sub_self] at eq
  constructor
  · have h₁ : (a^2+c^2+s^2-1)^2 = 0 := by
      nlinarith only [eq,sq_nonneg (a*b+c*d+s*t),sq_nonneg (a^2+c^2+s^2-1)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)
  · apply sq_eq_zero_iff.mp
    nlinarith only [eq,sq_nonneg (a*b+c*d+s*t),sq_nonneg (a^2+c^2+s^2-1)]

/-- In a tight row the first direction has a perpendicular partner. -/
theorem perpendicular {a b c d s t : ℝ} (u : a^2+b^2=1) (v : c^2+d^2=1)
    (w : s^2+t^2=1) (h : pairSum a b c d s t = 2) :
    a = 0 ∨ c = 0 ∨ s = 0 := by
  obtain ⟨mass,cross⟩ := tight u v w h
  have hprod : 2*a*c*(a*c+b*d) = 0 := by
    linear_combination
      (a*b+c*d-s*t)*cross - a^2*u - c^2*v + s^2*w + (a^2+c^2-s^2)*mass
  rcases eq_or_ne a 0 with ha | ha
  · exact Or.inl ha
  rcases eq_or_ne c 0 with hc | hc
  · exact Or.inr (Or.inl hc)
  have eq := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc)
  have sqs : s^2 = 0 := by
    linear_combination mass - (a*c-b*d)*eq - d^2*u - (1-a^2)*v
  exact Or.inr (Or.inr (sq_eq_zero_iff.mp sqs))

/-- A duplicate of the first direction forces the other two to be
copies of its perpendicular. -/
theorem duplicate {a b c d s t : ℝ} (u : a^2+b^2=1) (v : c^2+d^2=1)
    (w : s^2+t^2=1) (h : pairSum a b c d s t = 2) (hb : b = 0) :
    c = 0 ∧ s = 0 := by
  obtain ⟨mass,_⟩ := tight u v w h
  subst b
  constructor <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg c,sq_nonneg s]

#print axioms defect
#print axioms perpendicular
#print axioms duplicate
end OrchardRoots.Frame
