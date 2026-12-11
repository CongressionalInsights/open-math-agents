import Mathlib

/-!
Lemmas for four collinear points whose labels need not be exchangeable.
Projection away from one of three distinct directions in a plane, the
role-dependent frame bound, splitting the repeated partner, and variance
under drawing two different roles from four.
-/
namespace OrchardRoots.Ordered
open Finset

/-- The independent pair contribution to the expected squared frame norm.
Applies one matrix entry at a time, with a,b,c,d deviations from the common
isotropic entry t. -/
theorem frame_gap (a b c d t : ℝ) (h : a+b+c+d=0) :
    2*((a+t)*(b+t)+(a+t)*(c+t)+(a+t)*(d+t)+
      (b+t)*(c+t)+(b+t)*(d+t)+(c+t)*(d+t)) =
      12*t^2 - (a^2+b^2+c^2+d^2) := by
  linear_combination (a+b+c+d+6*t)*h

/-- For a nonzero planar part (x,y), choose between the first basis
direction and a third direction oblique to both basis directions. -/
theorem oblique {x y a b : ℝ} (nonzero : x ≠ 0 ∨ y ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (x ≠ 0 ∧ y ≠ 0) ∨ (a*x+b*y ≠ 0 ∧ a*y-b*x ≠ 0) := by
  by_cases hx : x = 0
  · have hy := nonzero.resolve_left (not_not.mpr hx)
    right
    simp [hx, ha, hb, hy]
  by_cases hy : y = 0
  · right
    simp [hy, ha, hb, hx]
  exact Or.inl ⟨hx,hy⟩

/-- Strictly increase the squared normal component of the unit direction
after projection. In coordinates adapted to the chosen direction, the
normal is z and projection drops the x coordinate. -/
theorem closer {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    z^2 / (x^2+y^2+z^2) < z^2 / (y^2+z^2) ∧
    z^2 / (y^2+z^2) < 1 := by
  constructor
  · apply div_lt_div_of_pos_left (by positivity) (by positivity)
    linarith [sq_pos_of_ne_zero hx]
  · apply (div_lt_one (by positivity : 0 < y^2+z^2)).mpr
    linarith [sq_pos_of_ne_zero hy]

/-- Given a fixed first slot, a,b,c are the conditional probabilities of
three choices of its repeated partner on the indicated type. -/
theorem split (a b c t : ℝ) (u : a+b=t) (v : b+c=t) (w : c+a=t) :
    a=t/2 ∧ b=t/2 ∧ c=t/2 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Sum over distinct ordered role assignments. -/
theorem distinct_roles (x y : Fin 4 → ℝ)
    (hx : ∑ i, x i = 0) :
    (∑ i, ∑ j, if i = j then 0 else x i*y j) = - ∑ i, x i*y i := by
  have full : ∑ i, ∑ j, x i*y j = 0 := by
    simp_rw [← mul_sum, ← sum_mul, hx, zero_mul]
  calc
    _ = ∑ i, ∑ j, (x i*y j - if i=j then x i*y j else 0) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by simp [sum_sub_distrib,full]

/-- Each distinct-role covariance is bounded below by minus a sixth
of the sum of the two variances. vx,vy include within-role variances. -/
theorem covariance (x y : Fin 4 → ℝ) (vx vy : ℝ)
    (hx : ∑ i, x i = 0) (sx : ∑ i, (x i)^2 ≤ 4*vx)
    (sy : ∑ i, (y i)^2 ≤ 4*vy) :
    -(vx+vy)/6 ≤ (∑ i, ∑ j, if i=j then 0 else x i*y j)/12 := by
  rw [distinct_roles x y hx]
  have h : (∑ i, 2*(x i*y i)) ≤ ∑ i, ((x i)^2+(y i)^2) := by
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]
  rw [← mul_sum, sum_add_distrib] at h
  linarith

/-- Three selected classes leave a strict variance gap even with role bias. -/
theorem three_gap (a b c xy xz yz ε : ℝ)
    (p : -(a+b)/6-ε ≤ xy) (q : -(a+c)/6-ε ≤ xz) (r : -(b+c)/6-ε ≤ yz) :
    (a+b+c)/3 ≤ (a+b+c+2*xy+2*xz+2*yz) + 6*ε := by
  linarith
#print axioms frame_gap
#print axioms oblique
#print axioms closer
#print axioms split
#print axioms covariance
#print axioms three_gap
end OrchardRoots.Ordered
