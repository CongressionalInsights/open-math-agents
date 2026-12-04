import Mathlib

/-! Algebraic and finite counting steps for the two incidence reductions. -/
namespace FiveRayProbesPinnedSpectra

/-- The product on a pair of heights has constant second difference. -/
theorem probe_second_difference (y z : ℝ) :
    (2-y)*(2-z) = 2*((1-y)*(1-z)) - ((0-y)*(0-z)) + 2 := by ring

/-- Agreement at three fixed heights certifies a quadratic polynomial identity. -/
theorem three_probes {p q r : ℝ} (h₀ : r = 0) (h₁ : p+q+r=0)
    (h₂ : 4*p+2*q+r=0) (t : ℝ) : p*t^2+q*t+r=0 := by
  have hp : p=0 := by linarith
  have hq : q=0 := by linarith
  simp [hp,hq,h₀]

/-- A quadratic with two distinct roots is a multiple of their monic product. -/
theorem fiber_factor {D S P y z : ℝ} (hne : y ≠ z)
    (hy : D*y^2-S*y+P=0) (hz : D*z^2-S*z+P=0) (t : ℝ) :
    D*t^2-S*t+P = D*((t-y)*(t-z)) := by
  have h : (y-z)*(D*(y+z)-S)=0 := by linear_combination hy-hz
  have hs := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  linear_combination hy + (t-y)*hs

/-- The readings at zero and one give the coefficients once a common denominator is known. -/
theorem reconstruct_fiber (D y z : ℝ) (t : ℝ) :
    D*t^2-D*(1+y*z-(1-y)*(1-z))*t+D*y*z=D*((t-y)*(t-z)) := by ring

/-- The two special probes collapse in the rational example. -/
theorem false_positive_probes (x : ℝ) (hx : x ≠ 0) (hx₁ : x-1 ≠ 0) :
    (-1-1/x)*(-1-1/(x-1))=(x+1)/(x-1) ∧
    (1-1/x)*(1-1/(x-1))=(x-2)/x ∧
    (0-1/x)*(0-1/(x-1))=1/(x*(x-1)) := by
  constructor
  · field_simp [hx,hx₁] <;> ring
  constructor <;> field_simp [hx,hx₁] <;> ring

/-- A linear denominator for the two-pole reading would vanish at two distinct poles. -/
theorem two_pole_obstruction (A : ℝ → ℝ) {d e : ℝ}
    (h : ∀ x, A x*x*(x-1)=d*x+e) : d=0 ∧ e=0 := by
  have h₀ := h 0
  have h₁ := h 1
  norm_num at h₀ h₁
  exact ⟨by linarith, by linarith⟩

/-- Reading the chord from the connector base multiplies the partner reading by its marked ratio. -/
theorem change_base (r s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (-r/s)*(s/t) = -r/t := by field_simp

/-- An injective recalibration permits at most the original number of forbidden sites. -/
theorem calibrated_site_count {M V : Type*} [DecidableEq V] (sites : Finset M)
    (values : Finset V) (f : M → V) (hf : Function.Injective f)
    (h : ∀ x ∈ sites, f x ∈ values) : sites.card ≤ values.card := by
  calc
    sites.card = (sites.image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ values.card := Finset.card_le_card (Finset.image_subset_iff.mpr h)

/-- After discarding L more frequent values, any remaining fibre costs at most total/(L+1). -/
theorem tail_frequency {V : Type*} [DecidableEq V] (top : Finset V) (x : V)
    (freq : V → ℕ) (hx : x ∉ top) (h : ∀ v ∈ top, freq x ≤ freq v) :
    (top.card+1)*freq x ≤ ∑ v ∈ insert x top, freq v := by
  rw [Finset.sum_insert hx, Nat.add_mul, one_mul, Nat.add_comm (freq x)]
  have hsum := Finset.sum_le_sum h
  simpa using hsum

/-- The size of any predicted union is bounded by its list size times the largest retained fibre. -/
theorem prediction_budget {V F : Type*} [DecidableEq F] (menu : Finset V)
    (partners : V → Finset F) (m : ℕ) (h : ∀ x ∈ menu, (partners x).card ≤ m) :
    (menu.biUnion partners).card ≤ menu.card*m :=
  Finset.card_biUnion_le_card_mul _ _ _ h

open Polynomial

/-- The three rational fits on five marked fibres satisfy the cleared identity globally. -/
theorem five_abscissas (rays : Finset ℝ) (hr : 5 ≤ rays.card)
    (A B C₀ D E F : Polynomial ℝ)
    (hA : A.natDegree ≤ 2) (hB : B.natDegree ≤ 2) (hC : C₀.natDegree ≤ 2)
    (hD : D.natDegree ≤ 1) (hE : E.natDegree ≤ 1) (hF : F.natDegree ≤ 1)
    (hits : ∀ x ∈ rays, ∃ y z : ℝ,
      A.eval x = D.eval x * (y*z) ∧
      B.eval x = E.eval x * ((1-y)*(1-z)) ∧
      C₀.eval x = F.eval x * ((2-y)*(2-z))) :
    C₀*D*E + A*E*F = C 2*(B+E)*D*F := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ rays
  · intro x hx
    obtain ⟨y,z,h₀,h₁,h₂⟩ := hits x hx
    simp only [eval_mul,eval_add,eval_C]
    rw [h₀,h₁,h₂]
    ring
  · have bound {p q r : Polynomial ℝ} (hp : p.natDegree ≤ 2)
        (hq : q.natDegree ≤ 1) (hr' : r.natDegree ≤ 1) : (p*q*r).natDegree ≤ 4 :=
      natDegree_mul_le_of_le (natDegree_mul_le_of_le hp hq) hr'
    have hBE : (B+E).natDegree ≤ 2 := natDegree_add_le_of_le hB hE
    have h₂BE := (natDegree_C_mul_le (2:ℝ) (B+E)).trans hBE
    exact lt_of_le_of_lt (max_le
      (natDegree_add_le_of_le (bound hC hD hE) (bound hA hE hF))
      (bound h₂BE hD hF)) (by omega)

/-- Two different genuine poles would force the third affine denominator to vanish identically. -/
theorem incompatible_poles (A B C₀ D E : ℝ → ℝ) {c d x₀ x₁ : ℝ}
    (h : ∀ x, C₀ x * D x * E x + A x * E x * (c*x+d)
        = 2*(B x + E x)*D x*(c*x+d))
    (h₀ : D x₀=0) (h₁ : E x₁=0) (hA : A x₀ ≠ 0) (hB : B x₁ ≠ 0)
    (hD : D x₁ ≠ 0) (hE : E x₀ ≠ 0) (hne : x₀ ≠ x₁) : c=0 ∧ d=0 := by
  have eq₀ := h x₀
  have eq₁ := h x₁
  simp only [h₀,mul_zero,zero_mul,zero_add] at eq₀
  simp only [h₁,mul_zero,zero_mul,add_zero] at eq₁
  have z₀ := (mul_eq_zero.mp eq₀).resolve_left (mul_ne_zero hA hE)
  have z₁ := (mul_eq_zero.mp eq₁.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hB) hD)
  have hh : c*(x₀-x₁)=0 := by linear_combination z₀-z₁
  have hc := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne)
  exact ⟨hc,by simpa [hc] using z₀⟩

/-- Weighted pairs with a common witness follow from the actual witness incidence count. -/
theorem shared_comparison_count {Z : Type*} (tuples : Finset Z) (degree : Z → ℕ) {m n : ℕ}
    (hsize : tuples.card ≤ n^7) (hmass : m ≤ ∑ z ∈ tuples, degree z) :
    m^2 ≤ n^7 * ∑ z ∈ tuples, (degree z)^2 := by
  calc
    _ ≤ (∑ z ∈ tuples, degree z)^2 := Nat.pow_le_pow_left hmass 2
    _ ≤ tuples.card * ∑ z ∈ tuples, (degree z)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := Nat.mul_le_mul_right _ hsize

end FiveRayProbesPinnedSpectra
