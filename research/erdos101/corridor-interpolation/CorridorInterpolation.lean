import Mathlib

namespace CorridorInterpolation

open Polynomial

/-- Two successive images on one complete four-point carrier fix its scale. -/
theorem chain_scale {a b c r h : ℝ} (hab : b ≠ a)
    (first : r*a+h=b) (second : r*b+h=c) : (c-b)/(b-a)=r := by
  apply (div_eq_iff (sub_ne_zero.mpr hab)).2
  linear_combination second.symm - first.symm

/-- A map preserving a third direction outside two eigenlines acts by a
scalar on the quotient by the pivot. -/
theorem third_direction {a b u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (fixed : (a*u)*v-(b*v)*u=0) : a=b := by
  have h : (a-b)*(u*v)=0 := by linear_combination fixed
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hu hv))

/-- At a fixed scale a third ray extends the first two precisely when the
three measured intercepts lie on one affine graph in the ray coordinate. -/
theorem three_intercepts {t u v a b c : ℝ} (different : u ≠ t) :
    (∃ k h : ℝ, k+h*t=a ∧ k+h*u=b ∧ k+h*v=c) ↔
      (u-t)*(c-a)=(v-t)*(b-a) := by
  constructor
  · rintro ⟨k,h,rfl,rfl,rfl⟩
    ring
  · intro eqn
    refine ⟨a-(b-a)/(u-t)*t,(b-a)/(u-t),by ring,?_,?_⟩
    · field_simp [sub_ne_zero.mpr different]
      ring
    · field_simp [sub_ne_zero.mpr different]
      linear_combination -eqn

/-- Concurrent projected transfer graphs in two independent coordinates
put all their finite centers on the same affine line. -/
theorem projected_concurrency {r x y a b c d : ℝ}
    (hx : (1-r)*x=b-r*a) (hy : (1-r)*y=d-r*c) :
    (x-a)*(d-c)=(y-c)*(b-a) := by
  have h₁ : (1-r)*(x-a)=b-a := by linear_combination hx
  have h₂ : (1-r)*(y-c)=d-c := by linear_combination hy
  rw [← h₁, ← h₂]
  ring

/-- When the quotient fixes the center baseline by one scalar, both
cross-incidences with the opposite axes follow in a center-adapted basis. -/
theorem scalar_baseline {a b c d k : ℝ} (hk : k ≠ 0)
    (first : (1+a, (0:ℝ))=(k,k*c)) (second : (b,(1:ℝ))=(0,k*(1+d))) :
    c=0 ∧ b=0 ∧ 1+a=k ∧ 1=k*(1+d) := by
  have hc : 0=k*c := congrArg Prod.snd first
  exact ⟨(mul_eq_zero.mp hc.symm).resolve_left hk,congrArg Prod.fst second,
    congrArg Prod.fst first,congrArg Prod.snd second⟩

/-- Two distinct observed roots prescribe the sum and product coefficients,
including the case in which the quadratic restricts identically to zero. -/
theorem two_endpoint_interpolation {A B C z w : ℝ} (hne : z ≠ w) :
    A*z^2+B*z+C=0 ∧ A*w^2+B*w+C=0 ↔ B = -A*(z+w) ∧ C=A*z*w := by
  constructor
  · rintro ⟨hz,hw⟩
    have diff : (z-w)*(A*(z+w)+B)=0 := by linear_combination hz - hw
    have b := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr hne)
    constructor
    · linarith
    · linear_combination hz - z*b
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

/-- If the pair sums and the direction times the pair sums both interpolate
quadratically on four spokes, then the pair sums are affine there. -/
theorem four_spoke_affine_test (f g : ℝ[X]) (directions : Finset ℝ)
    (four : 4 ≤ directions.card) (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 2)
    (matchOn : ∀ x ∈ directions, x*f.eval x=g.eval x) : f.natDegree ≤ 1 := by
  by_cases h : f=0
  · simp [h]
  have hdeg : (X*f-g).natDegree ≤ 3 := (natDegree_sub_le (X*f) g).trans
    (max_le (by rw [natDegree_X_mul h]; omega) (by omega))
  have ident : X*f-g=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ directions
    (by simpa using fun x hx => sub_eq_zero.mpr (matchOn x hx)) (by omega)
  have eq := congrArg natDegree (sub_eq_zero.mp ident)
  rw [natDegree_X_mul h] at eq
  omega

/-- The omitted next-to-leading coefficient tests interpolation at any
set of as many distinct roots as the degree bound. -/
theorem top_coefficients_from_roots (p : ℝ[X]) (s : Finset ℝ) (hs : 0 < s.card)
    (bound : p.natDegree ≤ s.card) (zeros : ∀ x ∈ s, p.eval x=0) :
    p.coeff (s.card-1) = -p.coeff s.card * (∑ x ∈ s, x) := by
  classical
  by_cases h : p=0
  · simp [h]
  have sub : s.val ≤ p.roots := Finset.val_le_iff_val_subset.mpr (by
    intro x hx
    exact (mem_roots h).mpr (zeros x hx))
  have cr : p.roots.card ≤ s.card := (card_roots' p).trans bound
  have same : s.val=p.roots := Multiset.eq_of_le_of_card_le sub cr
  have deg : p.natDegree=s.card := le_antisymm bound <|
    (show s.card ≤ p.roots.card from Multiset.card_le_card sub).trans (card_roots' p)
  have split : p.Splits := splits_iff_card_roots.mpr (by rw [← same,deg]; rfl)
  have v := split.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (deg ▸ hs), leadingCoeff, deg, ← same] at v
  simpa using v

/-- On the cuspidal cubic the nine parameters from four spokes sum to
minus three times the pivot parameter. -/
theorem nonflex_nine (p : ℝ[X]) (samples : Finset ℝ) (s : ℝ) (hs : s ≠ 0)
    (size : samples.card=9) (total : ∑ x ∈ samples, x = -3*s)
    (deg : p.natDegree ≤ 9) (missing : p.coeff 8=0)
    (zeros : ∀ x ∈ samples, p.eval x=0) : p=0 := by
  have v := top_coefficients_from_roots p samples (by omega) (by omega) zeros
  rw [total,size] at v
  norm_num [missing] at v
  by_contra ne
  have hd : p.natDegree=9 := le_antisymm deg (by
    rw [← size]
    exact card_le_degree_of_subset_roots (fun x hx => (mem_roots ne).mpr (zeros x hx)))
  have lead : p.coeff 9 ≠ 0 := by simpa [leadingCoeff,hd] using (leadingCoeff_ne_zero.mpr ne)
  rcases v with h | h
  · exact lead h
  · exact hs h

/-- Clearing the denominator in a central transfer to the other cubic
root gives a polynomial that is nonzero at its potential pole. -/
theorem cusp_transfer_pole (s a b c : ℝ) :
    ((-2*s)+2*s)*(a+b*(-2*s)+c*(-2*s)^3)+(2*(-2*s)+s) = -3*s := by ring

theorem oriented_sources {a b c d s : ℝ} (ha : 2*a < -s) (hb : 2*b < -s)
    (hc : 2*c < -s) (hd : 2*d < -s) : a+b+c+d ≠ -2*s := by linarith

end CorridorInterpolation
