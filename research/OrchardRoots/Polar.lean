import Mathlib

/-!
Local projective calculation. The center is [0,0,1] and a fixed ray has
points [u,v,s], [u,v,t]. Here Q and L mean their values at (u,v).
-/
namespace OrchardRoots.Polar
noncomputable section

def fit (Q L a s t : ℝ) := Q + (s+t)*L + a*s*t
def partner (Q L a s : ℝ) := -(Q+s*L)/(L+a*s)
def ray (A B C t : ℝ) := A + B*t + C*t^2

/-- On a cubic through the pivot the root sum determines the polar fit. -/
theorem cubic_pair {A B C s t : ℝ} (hne : s ≠ t)
    (hs : ray A B C s = 0) (ht : ray A B C t = 0) :
    fit B C 0 s t = 0 ∧ (C = 0 → A = 0 ∧ B = 0) := by
  unfold ray at hs ht
  have h : (s-t)*(B+(s+t)*C) = 0 := by linear_combination hs - ht
  have eq := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  constructor
  · simpa [fit] using eq
  · intro hc
    subst C
    simp only [mul_zero, add_zero] at eq
    subst B
    exact ⟨by simpa using hs, rfl⟩

/-- Testing the harmonic point on a conic through the pivot. -/
theorem harmonic (Q L s t : ℝ) :
    Q + 2*((s+t)/2)*L = 0 ↔ fit Q L 0 s t = 0 := by
  unfold fit
  ring_nf

theorem denominator_identity {Q L a s t : ℝ} (h : fit Q L a s t = 0) :
    (L+a*s)*(L+a*t) = L^2-a*Q := by
  unfold fit at h
  linear_combination a * h

/-- On an ordinary ray the rule is the same in both directions. -/
theorem reversible {Q L a s t : ℝ} (h : fit Q L a s t = 0) (ok : L^2-a*Q ≠ 0) :
    L+a*s ≠ 0 ∧ L+a*t ≠ 0 ∧ partner Q L a s = t ∧ partner Q L a t = s := by
  have nz : (L+a*s)*(L+a*t) ≠ 0 := (denominator_identity h).symm ▸ ok
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp nz
  refine ⟨p,q,?_,?_⟩
  · unfold partner
    rw [div_eq_iff p]
    unfold fit at h
    linear_combination -h
  · unfold partner
    rw [div_eq_iff q]
    unfold fit at h
    linear_combination -h

/-- An identically singular quadratic expression forces a zero factor
on every successful pair. -/
theorem singular {Q L a s t : ℝ} (h : fit Q L a s t = 0) (bad : L^2-a*Q = 0) :
    L+a*s = 0 ∨ L+a*t = 0 := mul_eq_zero.mp ((denominator_identity h).trans bad)

theorem evaluated_partner {Q L a s : ℝ} (ok : L+a*s ≠ 0) :
    fit Q L a s (partner Q L a s) = 0 := by
  have eq : partner Q L a s * (L+a*s) = -(Q+s*L) := div_mul_cancel₀ _ ok
  unfold fit
  linear_combination eq

#print axioms cubic_pair
#print axioms harmonic
#print axioms reversible
#print axioms singular
#print axioms evaluated_partner
end
end OrchardRoots.Polar
