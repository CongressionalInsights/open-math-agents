import ConicSevenRoots

namespace ConicFactor

open CubicExchange ConicSevenRoots

variable {K : Type*} [Field K]

/-- The ten cubic monomials, with coefficients transported to a target ring.
Taking the target to be a polynomial ring keeps equality coefficientwise
even over a finite field. -/
def form {A : Type*} [CommRing A] (c : K →+* A) (h : CubicExchange.Cubic K) (x y z : A) : A :=
  c h.lead * z^3 + c h.xRow.x * x*z^2 + c h.xRow.y * x^2*z +
  c h.xRow.z * x^3 + c h.yRow.x * y*z^2 + c h.yRow.y * y^2*z +
  c h.yRow.z * y^3 + c h.mixed.x * x^2*y + c h.mixed.y * x*y^2 +
  c h.mixed.z * x*y*z

theorem form_eval (h : CubicExchange.Cubic K) (p : Triple K) :
    form (RingHom.id K) h p.x p.y p.z = CubicExchange.eval h p := by
  simp [form, CubicExchange.eval, binary, linear]
  ring

/-- If the conic restriction is the zero polynomial, division by x²-yz
leaves this explicit homogeneous linear quotient and zero remainder. -/
theorem factor_of_restriction_zero {A : Type*} [CommRing A] (c : K →+* A)
    (h : CubicExchange.Cubic K) (hz : restriction h = 0) (x y z : A) :
    form c h x y z = (x^2-y*z) *
      (c h.xRow.z*x + c h.mixed.x*y + c h.xRow.y*z) := by
  have coeff (n : ℕ) := congrArg (fun p : Polynomial K => p.coeff n) hz
  have h0 := coeff 0
  have h1 := coeff 1
  have h2 := coeff 2
  have h3 := coeff 3
  have h4 := coeff 4
  have h5 := coeff 5
  have h6 := coeff 6
  simp only [restriction, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h0 h1 h2 h3 h4 h5 h6
  norm_num at h0 h1 h2 h3 h4 h5 h6
  rw [add_eq_zero_iff_eq_neg] at h2 h3 h4
  simp only [form, h0, h1, h2, h3, h4, h5, h6, map_zero, map_neg]
  ring

/-- Seven distinct parameter roots imply divisibility in K[X,Y,Z]. -/
theorem dvd_of_seven_roots (h : CubicExchange.Cubic K) (S : Finset K)
    (hz : ∀ u ∈ S, CubicExchange.eval h (point u 1) = 0)
    (count : 7 ≤ S.card ∨ (6 ≤ S.card ∧ CubicExchange.eval h (point 1 0) = 0)) :
    let x : MvPolynomial (Fin 3) K := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) K := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) K := MvPolynomial.X 2
    x^2-y*z ∣ form MvPolynomial.C h x y z := by
  dsimp only
  exact ⟨_, factor_of_restriction_zero _ h (restriction_zero h S hz count) _ _ _⟩

/-- Every off-conic zero lies on the same residual linear form. -/
theorem residual_vanishes (h : CubicExchange.Cubic K) (hz : restriction h = 0)
    (p : Triple K) (off : p.x^2 ≠ p.y*p.z) (hp : CubicExchange.eval h p = 0) :
    h.xRow.z*p.x + h.mixed.x*p.y + h.xRow.y*p.z = 0 := by
  rw [← form_eval, factor_of_restriction_zero _ h hz] at hp
  exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr off)

end ConicFactor
