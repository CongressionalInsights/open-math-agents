import Std

namespace Erdos101ShadowSign
open Lean.Grind Std

variable {K : Type} [CommRing K]

abbrev Point (K : Type) := K × K

def aff (a b : Point K) (t : K) : Point K :=
  (a.1 + t*(b.1-a.1), a.2 + t*(b.2-a.2))

def det (a b c : Point K) : K :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem shadow_area (a b c : Point K) (r s t : K) :
    det (aff b c (-s)) (aff a c t) (aff a b (1+r))
      = -((1+s)*r*t + s*(1-t)*(1+r)) * det a b c := by
  unfold aff det
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem shadow_factor_positive (r s t : K)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht' : t < 1) :
    0 < (1+s)*r*t + s*(1-t)*(1+r) := by
  have h₁ : 0 < 1+s := by grind
  have h₂ : 0 < 1+r := by grind
  have h₃ : 0 < 1-t := by grind
  have h₄ := OrderedRing.mul_pos h₁ hr
  have h₅ := OrderedRing.mul_pos h₄ ht
  have h₆ := OrderedRing.mul_pos hs h₃
  have h₇ := OrderedRing.mul_pos h₆ h₂
  grind

end Erdos101ShadowSign

namespace Erdos101OrderedShadow
open Lean.Grind Std Erdos101ShadowSign

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem shadow_nonzero (a b c : Point K) (r s t : K)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht' : t < 1)
    (h : det a b c ≠ 0) :
    det (aff b c (-s)) (aff a c t) (aff a b (1+r)) ≠ 0 := by
  rw [shadow_area]
  have hpos := shadow_factor_positive r s t hr hs ht ht'
  have hn : -((1+s)*r*t + s*(1-t)*(1+r)) ≠ 0 := by grind
  intro he
  rcases Field.of_mul_eq_zero he with hz | hz
  · exact hn hz
  · exact h hz

end Erdos101OrderedShadow
