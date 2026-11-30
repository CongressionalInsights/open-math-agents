import Mathlib

namespace ChartRestrictions

/-- The scalar chart x+y³ realizes every cubic with prescribed nonzero cubed
leading coefficient along an actual affine parametrized line. -/
theorem realize_cubic_on_line (a b c w : ℝ) (hw : w ≠ 0) :
    ∃ x y dx : ℝ, ∀ t : ℝ,
      (x + t*dx) + (y + t*w)^3 = a + b*t + c*t^2 + w^3*t^3 := by
  let y := c / (3 * w^2)
  refine ⟨a - y^3, y, b - 3*y^2*w, ?_⟩
  intro t
  dsimp [y]
  field_simp [hw] <;> ring

/-- An exceptional cubic level with a double line has identically zero
binary cubic discriminant after restriction, including degree drops. -/
theorem double_line_discriminant (p q r s : ℝ) :
    let a := p^2*r
    let b := p^2*s + 2*p*q*r
    let c := 2*p*q*s + q^2*r
    let d := q^2*s
    b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d = 0 := by
  dsimp
  ring

/-- For an interpolated vector the squared norm is its common endpoint norm
plus t(t-1) times the squared distance. The identity is coordinatewise. -/
theorem carrier_norm_coordinate (p q t : ℝ) :
    ((1-t)*p + t*q)^2 =
      (1-t)*p^2 + t*q^2 + t*(t-1)*(p-q)^2 := by ring

/-- Distinct spacing exponents remain distinct after s=t^h when
the degree in t is less than h. -/
theorem spacing_exponents {i j a b h : ℕ} (hi : i < h) (ha : a < h)
    (he : i + h * j = a + h * b) : i = a ∧ j = b := by
  have hm := congrArg (fun n : ℕ => n % h) he
  simp [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ha] at hm
  have heq : i = a := by simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ha] using hm
  subst a
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < h) (Nat.add_left_cancel he)⟩

end ChartRestrictions
