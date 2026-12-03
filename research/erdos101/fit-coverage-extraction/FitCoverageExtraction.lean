import Mathlib

namespace FitCoverageExtraction

open Finset

/-- Count ordered pairs of distinct fitted carriers using their common row labels. -/
theorem two_carrier_energy {R L : Type*} [DecidableEq L] (rows : Finset R)
    (lines : Finset L) (fits : R → L → Prop) [∀ r l, Decidable (fits r l)]
    (h : ∀ p ∈ lines.offDiag,
      (rows.filter (fun r => fits r p.1 ∧ fits r p.2)).card ≤ 8) :
    ∑ r ∈ rows, ((lines.bipartiteAbove fits r).offDiag).card ≤ 8 * lines.offDiag.card := by
  let both (r : R) (p : L × L) := fits r p.1 ∧ fits r p.2
  have eqrows (r : R) :
      (lines.bipartiteAbove fits r).offDiag = lines.offDiag.bipartiteAbove both r := by
    ext p
    simp [Finset.mem_offDiag, both, and_assoc, and_left_comm, and_comm]
  simp_rw [eqrows]
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  calc
    _ ≤ ∑ _p ∈ lines.offDiag, 8 := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

/-- The Cauchy–Schwarz consequence, retaining the linear term in the edge count. -/
theorem incidence_cauchy {R : Type*} (rows : Finset R) (d : R → ℕ) (B : ℕ)
    (energy : (∑ r ∈ rows, d r * (d r - 1)) ≤ B) :
    (∑ r ∈ rows, d r)^2 ≤ rows.card * ((∑ r ∈ rows, d r) + B) := by
  have expand (x : ℕ) : x^2 = x + x*(x-1) := by
    cases x with
    | zero => decide
    | succ x => simp [pow_two, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  calc
    _ ≤ rows.card * (∑ r ∈ rows, (d r)^2) := sq_sum_le_card_mul_sum_sq
    _ = rows.card * ((∑ r ∈ rows, d r) + ∑ r ∈ rows, d r * (d r - 1)) := by
      simp_rw [expand, Finset.sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left energy _)

/-- Two directions meeting the cap give the sharp local product bound. -/
theorem paired_ray_budget (s t : ℕ) (hs : s ≤ 3) (ht : t ≤ 3) :
    2*s*t ≤ 3*(s+t) := by
  nlinarith [Nat.mul_le_mul_right t hs, Nat.mul_le_mul_left s ht]

/-- Comparing the local edge budget with a fixed-density lower estimate. -/
theorem coverage_threshold (m n T k δ : ℝ) (hk : 0 ≤ k) (hm : δ*n^2 ≤ m)
    (cap : 4*k*m ≤ 3*T*(n-1)) : 4*k*δ*n^2 ≤ 3*T*(n-1) := by
  nlinarith [mul_le_mul_of_nonneg_left hm hk]

/-- First and second coefficients of the reciprocal mate along a line through its pivot. -/
theorem mate_jet (c l q a v t : ℝ) :
    (c+t*l)*(a+t*v) - (c+2*t*l+t^2*q)*a =
      t*(c*v-l*a) + t^2*(l*v-q*a) := by ring

/-- The first reciprocal coefficient at a self-polar pivot forces the diagonal value to vanish. -/
theorem diagonal_at_anchor (l g : ℝ) (hl : l ≠ 0) (h : l*g = 0) : g = 0 :=
  (mul_eq_zero.mp h).resolve_left hl

/-- Differentiating an identically zero diagonal and the reciprocal identity gives the second jet. -/
theorem vanishing_diagonal_jet (l A B q g : ℝ) (hg : g = 0)
    (hdiag : B + 2*A = 0) (hrecip : l*A - q*g - l*B = 0) : l*A = 0 := by
  subst g
  linear_combination (1/3 : ℝ)*hrecip + (l/3)*hdiag

/-- A nonzero linear form times a linear form vanishes identically only if the latter vanishes. -/
theorem linear_factor_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (l A : V →ₗ[ℝ] ℝ) (w : V) (hw : l w ≠ 0) (h : ∀ v, l v * A v = 0) : A = 0 := by
  have hw' : A w = 0 := (mul_eq_zero.mp (h w)).resolve_left hw
  ext v
  by_cases hv : l v = 0
  · have hsum := h (v+w)
    simpa [hv, hw', hw] using hsum
  · exact (mul_eq_zero.mp (h v)).resolve_left hv

/-- The diagonal of the polar tensor used in the universal-row control. -/
theorem cusp_polar_diagonal (x y z : ℝ) :
    3*x*x^2 - z*(2*y*z) - y*z^2 = 3*(x^3-y*z^2) := by ring

/-- A linear polar vanishing at two distinct spanning endpoints also vanishes at both shared marks. -/
theorem two_triples_shared_polar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (a b c d : V) (i j k m : ℝ)
    (ha : a = i • c + j • d) (hb : b = k • c + m • d)
    (hc : L c = 0) (hd : L d = 0) : L a = 0 ∧ L b = 0 := by
  simp [ha, hb, hc, hd]

/-- Binary cubic polarization on a line gives the logarithmic derivative after normalization. -/
theorem line_cubic_derivative (a b c d t : ℝ) :
    deriv (fun x : ℝ => a + 3*b*x + 3*c*x^2 + d*x^3) t =
      3*(b + 2*c*t + d*t^2) := by
  simp (disch := fun_prop) [deriv_add, deriv_const_mul, deriv_pow]
  ring

end FitCoverageExtraction
