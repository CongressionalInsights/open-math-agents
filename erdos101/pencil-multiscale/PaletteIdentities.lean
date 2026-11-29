import Std

namespace Erdos101PaletteIdentities
open Lean.Grind

/-- The slope change in the common chart of the four parallel supports. -/
theorem slope_step {R : Type} [CommRing R] (v w d e invA invB : R)
    (h : v + (d - e) * invB = w + (d - e) * invA) :
    w - v = (d - e) * (invB - invA) := by
  grind

/-- A common source and target constrain the images to one affine line. -/
theorem common_source_target {R : Type} [CommRing R] (s x u v : R) :
    s * x + (v - s * u) = v + s * (x - u) := by
  grind

/-- The two gain equations give the corresponding coordinate of the weighted lift. -/
theorem weighted_coordinate {R : Type} [CommRing R]
    (a b c t s ha hb hc : R)
    (hcol : c = (1 - t) * a + t * b)
    (hweight : hc = (1 - s) * ha + s * hb)
    (hgain : t * hc = s * hb) :
    hc * c = (1 - s) * ha * a + s * hb * b := by
  grind

/-- A differing coordinate of the first two marks recovers the second gain. -/
theorem gain_from_weighted_coordinate {R : Type} [Field R]
    (a b c t s ha hb hc : R) (hne : a ≠ b)
    (hcol : c = (1 - t) * a + t * b)
    (hweight : hc = (1 - s) * ha + s * hb)
    (hlift : hc * c = (1 - s) * ha * a + s * hb * b) :
    t * hc = s * hb := by
  have hprod : (t * hc - s * hb) * (b - a) = 0 := by
    grind
  have hdiff : b - a ≠ 0 := by grind
  have : t * hc - s * hb = 0 := by
    rcases Field.of_mul_eq_zero hprod with h | h
    · exact h
    · exact False.elim (hdiff h)
  grind

end Erdos101PaletteIdentities
