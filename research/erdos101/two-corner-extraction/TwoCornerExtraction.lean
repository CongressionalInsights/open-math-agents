import Mathlib

namespace TwoCornerExtraction

/-- Inside a finite-dimensional row, at most its dimension many tests cut out the intersection
of an arbitrary family. The tests may depend on the row. -/
theorem core_intersection_witness {K V I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (tests : I → Submodule K V) (row : Submodule K V) :
    ∃ s : Finset I, s.card ≤ Module.finrank K row ∧
      ∀ x ∈ row, (∀ i ∈ s, x ∈ tests i) → ∀ i, x ∈ tests i := by
  classical
  by_cases h : ∀ i, row ≤ tests i
  · exact ⟨∅, by simp, fun x hx _ i => h i hx⟩
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  let W := row ⊓ tests i
  have hlt : W < row := lt_of_le_of_ne inf_le_left (by
    intro hEq
    exact hi (calc row = W := hEq.symm
                   _ ≤ tests i := inf_le_right))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨s, hs, hw⟩ := core_intersection_witness tests W
  refine ⟨insert i s, (Finset.card_insert_le i s).trans (by omega), ?_⟩
  intro x hx he
  exact hw x ⟨hx, he i (by simp)⟩ (fun j hj => he j (Finset.mem_insert_of_mem hj))
termination_by Module.finrank K row

/-- Only the row budget, summed once over the vertices, enters the erasure estimate. -/
theorem corner_erasure_budget {I : Type*} (verts : Finset I) (deg loss : I → ℝ)
    (m r τ : ℝ) (hdeg : ∑ i ∈ verts, deg i = 3*m)
    (h : ∀ i ∈ verts, loss i ≤ (r*τ)*deg i) :
    ∑ i ∈ verts, loss i ≤ 3*r*τ*m := by
  calc
    _ ≤ ∑ i ∈ verts, (r*τ)*deg i := Finset.sum_le_sum h
    _ = _ := by rw [← Finset.mul_sum, hdeg]; ring

/-- After erasure, independent row samples at the designated corners give this lower bound. -/
theorem sampled_coverage_lower (α r τ clean score : ℝ) (k : ℕ) (hτ : 0 ≤ τ)
    (hbudget : 3*r*τ ≤ α/2) (hclean : α-3*r*τ ≤ clean)
    (hscore : clean*τ^k ≤ score) : (α/2)*τ^k ≤ score :=
  (mul_le_mul_of_nonneg_right (by linarith : α/2 ≤ clean) (pow_nonneg hτ k)).trans hscore

/-- When two involutions have involutive product, their two orders coincide. -/
theorem commute_of_square_one_product {G : Type*} [Group G] (a b : G)
    (ha : a*a=1) (hb : b*b=1) (hab : (a*b)*(a*b)=1) : a*b=b*a := by
  have hi : (a*b)*(b*a)=1 := by
    calc
      _ = a*(b*b)*a := by simp only [mul_assoc]
      _ = 1 := by rw [hb, mul_one, ha]
  calc
    a*b = (a*b)*((a*b)*(b*a)) := by rw [hi, mul_one]
    _ = ((a*b)*(a*b))*(b*a) := (mul_assoc ..).symm
    _ = b*a := by rw [hab, one_mul]

/-- If each rich family has few centers, pairs from a common family have small total weight. -/
theorem same_axis_pair_budget {I : Type*} (axes : Finset I) (size : I → ℕ) (hmax : ℕ)
    (h : ∀ i ∈ axes, size i ≤ hmax) :
    ∑ i ∈ axes, size i ^ 2 ≤ hmax * ∑ i ∈ axes, size i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => by
    simpa [pow_two] using Nat.mul_le_mul_right (size i) (h i hi))

/-- The missing quadratic coefficient in a four-root line section determines the pair product. -/
theorem quartic_pair_product {F : Type*} [Field F] (s b c d : F)
    (h₁ : s+b+c+d=0) (h₂ : s*b+s*c+s*d+b*c+b*d+c*d=0) :
    b*c=(b+c)^2+s*(b+c)+s^2 := by
  linear_combination h₂ - (s+b+c)*h₁

/-- Discriminant for a second pair of roots in a quartic graph section. -/
theorem quartic_pair_discriminant {F : Type*} [CommRing F] (s t : F) :
    t^2-4*(t^2+s*t+s^2) = -3*t^2-4*s*t-4*s^2 := by ring

/-- The quadratic character sum is nondegenerate except at the zero center in odd
characteristic different from three. -/
theorem quartic_discriminant_in_parameter {F : Type*} [CommRing F] (s : F) :
    (-4*s)^2-4*(-3)*(-4*s^2) = -32*s^2 := by ring

/-- The nonconstant opposite-dyad coordinates follow from elementary symmetric functions. -/
theorem quartic_dyad_coordinates {F : Type*} [CommRing F] (b c : F) :
    (b*c^4+c*b^4, b^4+c^4) =
    ((b*c)*((b+c)^3-3*(b*c)*(b+c)), (b+c)^4-4*(b*c)*(b+c)^2+2*(b*c)^2) := by
  apply Prod.ext <;> dsimp <;> ring

/-- Value of one symmetric row equation on the quartic opposite pair with sum t. -/
def quarticRowValue {F : Type*} [CommRing F] (s t a b c d e f : F) : F :=
  let u := t^2+s*t+s^2
  a*u + b*u*(t^3-3*u*t) + c*t + d*u^4 + e*(t^4-4*u*t^2+2*u^2) + f

/-- A nonzero local equation captures at most eight distinct opposite-pair parameters.
The characteristic hypothesis is exactly what the degree-five pivot needs. -/
theorem quartic_row_fit_card {F : Type*} [Field F] (two_ne : (2 : F) ≠ 0)
    (s a b c d e f : F) (nonzero : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0))
    (params : Finset F) (fit : ∀ t ∈ params, quarticRowValue s t a b c d e f = 0) :
    params.card ≤ 8 := by
  classical
  let v : Fin 9 → F := ![
    a*s^2+d*s^8+2*e*s^4+f, a*s-3*b*s^4+c+4*d*s^7+4*e*s^3,
    a-6*b*s^3+10*d*s^6+2*e*s^2, -8*b*s^2+16*d*s^5,
    -5*b*s+19*d*s^4-e, -2*b+16*d*s^3, 10*d*s^2, 4*d*s, d]
  let p := Polynomial.ofFn 9 v
  have eval (x : F) : p.eval x = quarticRowValue s x a b c d e f := by
    simp [p, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, Fin.sum_univ_succ, v, quarticRowValue] <;> ring
  by_contra! hcard
  have hdeg : p.natDegree < 9 := Polynomial.ofFn_natDegree_lt (by decide) v
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p params
    (fun x hx => (eval x).trans (fit x hx)) (by omega)
  have hv : v = 0 := Polynomial.injective_ofFn 9 (hp.trans (Polynomial.ofFn_zero 9).symm)
  have h (j : Fin 9) : v j = 0 := congrFun hv j
  have hd : d = 0 := h 8
  have hb : b = 0 := by simpa [v, hd, two_ne] using h 5
  have he : e = 0 := by simpa [v, hd, hb] using h 4
  have ha : a = 0 := by simpa [v, hd, hb, he] using h 2
  have hc : c = 0 := by simpa [v, hd, hb, he, ha] using h 1
  have hf : f = 0 := by simpa [v, hd, he, ha] using h 0
  exact nonzero ⟨ha, hb, hc, hd, he, hf⟩

/-- On a cubic chord with abscissae summing to zero, a 1:2 split has a single shape. -/
theorem cubic_one_two_shape (a b c : ℤ) (h₁ : a+b+c=0) (h₂ : c-b=2*(b-a)) :
    ∃ h : ℤ, a = -4*h ∧ b = -h ∧ c = 5*h := by
  exact ⟨-b, by omega, by omega, by omega⟩

end TwoCornerExtraction
