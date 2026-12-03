import Mathlib

namespace MultibaseRankFive

/-- Three reversing views of one quadruple choose among two physical pairings. -/
theorem three_views_repeat (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- If every marked tangent carries four marks, the per-point bound gives n/2. -/
theorem complete_tangent_budget {L P : Type*} (lines : Finset L) (marks : Finset P)
    (inc : L → P → Prop) [∀ l p, Decidable (inc l p)]
    (four : ∀ l ∈ lines, 4 ≤ (marks.bipartiteAbove inc l).card)
    (two : ∀ p ∈ marks, (lines.bipartiteBelow inc p).card ≤ 2) :
    2 * lines.card ≤ marks.card := by
  have h : lines.card * 4 ≤ marks.card * 2 := by
    simpa [nsmul_eq_mul] using (Finset.card_nsmul_le_card_nsmul (R := ℕ) inc four two)
  omega

/-- Along one line the required ratio gives at most two possible affine slopes. -/
theorem slope_choices (m n u : ℝ) (hu : u ≠ 0) (h : m^2*u = n^2*u) :
    m = n ∨ m = -n := by
  have h0 : u*((m-n)*(m+n)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hu) with hmn | hmn
  · left; linarith
  · right; linarith

/-- The symmetric form on a genuine secant fixes the quadratic mate up to scale. -/
theorem secant_mate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s u : V) (α β : ℝ)
    (h : B u (α • u + β • s) = 0) :
    B u s • (α • u + β • s) = α • (B u s • u - B u u • s) := by
  simp only [map_add, map_smul, smul_eq_mul] at h
  rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  rw [mul_comm (B u s) α, show B u s * β = -(α * B u u) by linarith]
  simp [sub_eq_add_neg]

/-- A common witness at two vertices puts the remaining vertex on its own polar. -/
theorem common_form_contact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s u x : V) (a b : ℝ)
    (hx : x = a • u + b • s) (hs : B x s = 0) (hu : B x u = 0) : B x x = 0 := by
  calc
    B x x = B x (a • u + b • s) := congrArg (B x) hx
    _ = 0 := by simp [hs,hu]

/-- The two polars at the new representative in the binary secant calculation. -/
theorem mate_polars (a b c : ℝ) :
    a*a - b*c = a^2-b*c ∧ a^2*b - 2*a*b*a + b^2*c = -b*(a^2-b*c) := by
  constructor <;> ring

/-- The second quadratic mate is the original projective point. -/
theorem mate_twice {V : Type*} [AddCommGroup V] [Module ℝ V] (s u : V) (a b d : ℝ) :
    d • (a • u - b • s) - (-b*d) • s = (a*d) • u := by
  rw [smul_sub, smul_smul, smul_smul, mul_comm d a, mul_comm d b, neg_mul, neg_smul]
  abel

/-- Projection from a center outside an odd cubic has three generic sheets. -/
theorem involution_on_three_has_fixed (f : Fin 3 → Fin 3) (h : ∀ x, f (f x) = x) :
    ∃ x, f x = x := by
  revert f
  decide

/-- The cuspidal cubic has exactly the indicated nontrivial collinearity relation. -/
theorem cusp_chord_determinant (a b c : ℝ) :
    a*(b^3-c^3) - a^3*(b-c) + b*c^3-b^3*c =
      -(a-b)*(a-c)*(b-c)*(a+b+c) := by ring

/-- The common cubic polar at three original collinear points on the cusp. -/
theorem cusp_polar_zero (a b c : ℝ) (h : a+b+c = 0) :
    3*a*b*c - a^3-b^3-c^3 = 0 := by
  linear_combination -(a^2+b^2+c^2-a*b-a*c-b*c)*h

/-- The exterior point at infinity and the original vertex share a horizontal level
after the affine shear. This gives both the collinearity and the polar constraint. -/
theorem cusp_exterior_mate (h t : ℝ) (ht : t ≠ 0) :
    t*(h/t) = h ∧ (t^3-3*h*t+3*h^2/t)-3*h*(h/t) = t^3-3*h*t := by
  constructor <;> field_simp <;> ring

/-- The coefficient of 1/h used to exclude triples with two exterior mates. -/
theorem two_mate_coefficient (r k t : ℝ) (hr : r ≠ 0) (hk : k ≠ 0) (ht : t ≠ 0) :
    r*k*(r^2+r*k+k^2)*t ≠ 0 := by
  have hp : 0 < r^2+r*k+k^2 := by
    nlinarith [sq_pos_of_ne_zero hr, sq_nonneg (r+2*k)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hr hk) hp.ne') ht

end MultibaseRankFive
