import Mathlib

/-! Finite generic projection for the product with a three-by-three square.
The tag coordinates retain their horizontal and vertical directions. -/
namespace SquareLift
open Polynomial Finset
open scoped Classical Polynomial

/-- Each minor of the two differences in four-space gets its own coefficient.
The first base minor occurs at degrees nine and six with opposite signs. -/
theorem square_determinant (t x y s u X Y S U : ℝ) :
    (t*x+t^2*y+s)*(t^4*X+t^8*Y+U) - (t^4*x+t^8*y+u)*(t*X+t^2*Y+S) =
    (t^9-t^6)*(x*Y-y*X) + t^8*(s*Y-y*S) + t^4*(s*X-x*S) +
      t^2*(y*U-u*Y) + t*(x*U-u*X) + (s*U-u*S) := by ring

noncomputable def finiteTest (x y a b : ℝ) : ℝ[X] :=
  C b*(Polynomial.X*C x+Polynomial.X^2*C y) +
  C a*(Polynomial.X^4*C x+Polynomial.X^8*C y) - C (a*b)

noncomputable def idealTest (x y a b : ℝ) : ℝ[X] :=
  C (b*x)*Polynomial.X + C (b*y)*Polynomial.X^2 +
  C (a*x)*Polynomial.X^4 + C (a*y)*Polynomial.X^8

/-- A finite witness intersection and a corner diagonal cannot agree
identically under these lifts, even if the intersection equals its first target. -/
theorem finite_test_nonzero (x y a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    finiteTest x y a b ≠ 0 := by
  intro h
  have e := congrArg (Polynomial.eval 0) h
  simp [finiteTest,ha,hb] at e

theorem ideal_test_nonzero (x y a b : ℝ) (hb : b ≠ 0) (ray : x ≠ 0 ∨ y ≠ 0) :
    idealTest x y a b ≠ 0 := by
  intro h
  have e₁ := congrArg (fun p : ℝ[X] => p.coeff 1) h
  have e₂ := congrArg (fun p : ℝ[X] => p.coeff 2) h
  simp only [idealTest,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_zero] at e₁ e₂
  norm_num at e₁ e₂
  rcases ray with hx | hy
  · exact hx (e₁.resolve_left hb)
  · exact hy (e₂.resolve_left hb)

/-- One parameter avoids the union of all unwanted triple, coordinate and
mixed-incidence degeneracies once each individual test is nonzero. -/
theorem avoid_all (tests : Finset ℝ[X]) (good : ∀ p ∈ tests, p ≠ 0) :
    ∃ t : ℝ, ∀ p ∈ tests, p.eval t ≠ 0 := by
  classical
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (tests.biUnion fun p => p.roots.toFinset)
  refine ⟨t,?_⟩
  intro p hp zero
  exact ht (mem_biUnion.mpr ⟨p,hp,Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (good p hp)).mpr zero)⟩)

end SquareLift
#print axioms SquareLift.square_determinant
#print axioms SquareLift.finite_test_nonzero
#print axioms SquareLift.ideal_test_nonzero
#print axioms SquareLift.avoid_all
