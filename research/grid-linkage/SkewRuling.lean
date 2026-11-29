import Mathlib

namespace SkewRuling

abbrev Form := MvPolynomial (Fin 3) ℝ

/-- A nonzero right kernel vector forces the evaluated determinant to vanish. -/
theorem kernel_det {a b c d u v : ℝ} (hn : u ≠ 0 ∨ v ≠ 0)
    (h₁ : a*u + b*v = 0) (h₂ : c*u + d*v = 0) : a*d-b*c=0 := by
  rcases hn with hu | hv
  · have h : (a*d-b*c)*u=0 := by linear_combination d*h₁-b*h₂
    exact (mul_eq_zero.mp h).resolve_right hu
  · have h : (a*d-b*c)*v=0 := by linear_combination a*h₂-c*h₁
    exact (mul_eq_zero.mp h).resolve_right hv

/-- Equal-degree nonzero forms cannot divide one another unless proportional. -/
theorem proportional_of_dvd {a c : Form} (ha : a ≠ 0) (hc : c ≠ 0)
    (hd : a.totalDegree = c.totalDegree) (h : a ∣ c) :
    ∃ k : ℝ, c = a * MvPolynomial.C k := by
  obtain ⟨q, hq⟩ := h
  have hn : q ≠ 0 := by intro e; simp [e, hq] at hc
  have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha hn
  rw [← hq] at hdeg
  have hz : q.totalDegree = 0 := by omega
  exact ⟨q.coeff 0, hq.trans (congrArg (a * ·) (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz))⟩

/-- Coprimality of a proper anchor pair excludes an identically zero determinant. -/
theorem det_nonzero {a b c d : Form} (ha : a ≠ 0) (hc : c ≠ 0)
    (hd : a.totalDegree = c.totalDegree) (hcop : IsRelPrime a b)
    (hind : ¬ ∃ k : ℝ, c = a * MvPolynomial.C k) : a*d-b*c ≠ 0 := by
  intro hz
  have eq := sub_eq_zero.mp hz
  have h : a ∣ b*c := ⟨d, eq.symm⟩
  exact hind (proportional_of_dvd ha hc hd (hcop.dvd_of_dvd_mul_left h))

/-- Sum the secant budgets over all irreducible components of the dual locus. -/
theorem dual_component_budget {ι L : Type*} [DecidableEq L]
    (I : Finset ι) (lines : ι → Finset L) (deg : ι → ℕ) (N D : ℕ)
    (hc : ∀ i ∈ I, (lines i).card ≤ deg i * N) (hd : ∑ i ∈ I, deg i ≤ D) :
    (I.biUnion lines).card ≤ D*N := by
  calc
    _ ≤ ∑ i ∈ I, (lines i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, deg i*N := Finset.sum_le_sum hc
    _ = (∑ i ∈ I, deg i)*N := (Finset.sum_mul ..).symm
    _ ≤ D*N := Nat.mul_le_mul_right N hd

end SkewRuling
