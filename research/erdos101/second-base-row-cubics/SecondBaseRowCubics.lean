import Mathlib

namespace SecondBaseRowCubics

/-- Eliminate the two coefficients of the same physical secant. -/
theorem row_cubic_zero (a b q r l m : ℝ) (ha : a ≠ 0)
    (h₁ : a * q + b * l = 0) (h₂ : a * r + b * m = 0) :
    q * m - r * l = 0 := by
  apply (mul_eq_zero.mp (show a * (q * m - r * l) = 0 by
    linear_combination m * h₁ - l * h₂)).resolve_left ha

/-- Apply the elimination to the original vectors and bilinear forms. -/
theorem cubic_on_actual_secant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M N : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (s u x : V) (a b : ℝ) (ha : a ≠ 0)
    (hx : x = a • u + b • s) (hm : M u x = 0) (hn : N u x = 0) :
    M u u * N u s - N u u * M u s = 0 := by
  subst x
  simp only [map_add, map_smul, smul_eq_mul] at hm hn
  exact row_cubic_zero _ _ _ _ _ _ ha hm hn

/-- The quadratic restriction on a fiber, evaluated on two distinct roots. -/
theorem secant_vieta (a b c x y : ℝ) (hxy : x ≠ y)
    (hx : a*x^2 + b*x + c = 0) (hy : a*y^2 + b*y + c = 0) :
    a * (x+y) = -b ∧ a*x*y = c := by
  have h : a * (x+y) + b = 0 := by
    apply (mul_eq_zero.mp (show (x-y) * (a*(x+y)+b) = 0 by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  constructor
  · linarith
  · linear_combination x * h - hx

/-- A syzygy of the coefficients supplies a symmetric form on both endpoints. -/
theorem dyad_from_syzygy (a b c q l e x y : ℝ) (ha : a ≠ 0)
    (hs : a * (x+y) = -b) (hp : a*x*y = c) (h : a*q - b*l + e*c = 0) :
    q + l*(x+y) + e*x*y = 0 := by
  apply (mul_eq_zero.mp (show a * (q + l*(x+y) + e*x*y) = 0 by
    linear_combination h + l * hs + e * hp)).resolve_left ha

/-- In center coordinates these factored quadrics give the harmonic mate. -/
theorem factored_dyad (l h x y : ℝ) (hl : l ≠ 0)
    (he : l*h + l*(x+y) = 0) : y = -h-x := by
  have e : h+x+y = 0 := by
    apply (mul_eq_zero.mp (show l * (h+x+y) = 0 by
      linear_combination he)).resolve_left hl
  linarith

/-- Homology outputs differ by a vector on the line of centers. -/
theorem homology_join {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s t u : V) (a b : ℝ) :
    (u - (2*b) • t) - (u - (2*a) • s) = (2:ℝ) • (a • s - b • t) := by
  simp only [smul_sub, smul_smul]
  abel

/-- The scalar test for a prescribed intersection on the center line. -/
theorem constant_join_test (p q a b : ℝ) :
    p * (-b) - q*a = 0 ↔ q*a + p*b = 0 := by constructor <;> intro h <;> linarith

/-- A common join on a spanning set of physical columns forces dependent axis forms. -/
theorem axis_relation_on_spanning_columns {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ τ : V →ₗ[ℝ] ℝ) (p q : ℝ) (columns : Set V)
    (hs : Submodule.span ℝ columns = ⊤)
    (h : ∀ u ∈ columns, q * σ u + p * τ u = 0) : q • σ + p • τ = 0 := by
  have hk : Submodule.span ℝ columns ≤ LinearMap.ker (q • σ + p • τ) := by
    apply Submodule.span_le.mpr
    intro u hu
    exact h u hu
  ext v
  have hv : v ∈ Submodule.span ℝ columns := by rw [hs]; trivial
  exact hk hv

/-- Trace of the two distinct carrier involutions in pole coordinates. -/
theorem distinct_pairing_trace (a b u v m c : ℝ) :
    2*a*m*(b-c) + (u-a^2)*m^2 + 2*b*c + v-b^2-c^2 =
      u*m^2 + v - (c+m*a-b)^2 := by ring

/-- The two trace-zero matrices anticommute exactly at trace product zero. -/
theorem traceless_anticommutator (a b c d e f : ℝ) :
    (a*d+b*f)+(d*a+e*c) = 2*a*d+b*f+c*e ∧
    (a*e-b*d)+(d*b-e*a) = 0 ∧
    (c*d-a*f)+(f*a-d*c) = 0 ∧
    (c*e+a*d)+(f*b+d*a) = 2*a*d+b*f+c*e := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Algebra behind the two-slope alternative for off-axis four-point carriers. -/
theorem nonaffine_carrier_slopes (m n u v : ℝ) (hu : u ≠ 0)
    (hm : m^2*u = v) (hn : n^2*u = v) : m = n ∨ m = -n := by
  have h : (m-n)*(m+n) = 0 := by
    apply (mul_eq_zero.mp (show u*((m-n)*(m+n)) = 0 by
      linear_combination hm - hn)).resolve_left hu
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

/-- Two actual affine point reflections act by a translation when rebased. -/
theorem rebased_reflections {V : Type*} [AddCommGroup V] (a b u : V) :
    (b+b) - ((a+a)-u) = u + ((b+b)-(a+a)) := by abel

/-- Both orders of two translations have the same named terminal if defined. -/
theorem translation_square {V : Type*} [AddCommGroup V] (u b c : V) :
    (u+b)+c = (u+c)+b := by abel

end SecondBaseRowCubics
