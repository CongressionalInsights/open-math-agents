import Mathlib

namespace SweepOrder

/-- Summing two adjacent crossing equations retains the same slope gaps. -/
theorem shared_gap (a b c u v w x y : ℝ)
    (h₁ : (b-a)*x = u-v) (h₂ : (c-b)*y = v-w) :
    (b-a)*x + (c-b)*y = u-w := by linarith

/-- Odds coordinates for a crossing of lines through (0,0) and (1,0). -/
theorem crossing_odds (a b t : ℝ) (ha : a ≠ 0) (ht : t ≠ 1)
    (h : a*t = b*(t-1)) : t/(1-t) = -b/a := by
  have hd : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  field_simp [hd, ha]
  linarith

/-- Three reciprocal comparisons in two pencils cannot make a strict cycle.
Here a,b,c are absolute first-pencil slopes, x,y,z absolute second-pencil slopes. -/
theorem no_three_cycle (a b c x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : y/a < x/b) (h₂ : z/b < y/c) : z/a < x/c := by
  apply (div_lt_div_iff₀ ha hc).2
  have hxy := (div_lt_div_iff₀ ha hb).1 h₁
  have hyz := (div_lt_div_iff₀ hb hc).1 h₂
  linarith

/-- Cross-multiplication gives the same sign throughout a pole-free interval. -/
theorem odds_difference (s t : ℝ) (hs : s ≠ 1) (ht : t ≠ 1) :
    t/(1-t) - s/(1-s) = (t-s)/((1-t)*(1-s)) := by
  field_simp [sub_ne_zero.mpr (Ne.symm hs), sub_ne_zero.mpr (Ne.symm ht)]
  ring

/-- The sign of the difference of two matched slope products is read from
the two crossing times, their positions relative to the second center,
and the side of that center occupied by each first-pencil line. -/
theorem signed_comparison (a b c d s t : ℝ)
    (hs : a*s = d*(s-1)) (ht : c*t = b*(t-1)) :
    (a*b-c*d)*((1-s)*(1-t)) = (a*c)*(s-t) := by
  linear_combination (a*(1-s))*ht - (c*(1-t))*hs

/-- Its sign uses only the relative orders of the indicated events and
the sides of the second center occupied by two first-pencil wires. -/
def comparisonScore (a c s t : ℝ) : ℝ := (a*c)*(s-t)*((1-s)*(1-t))

theorem score_positive (a b c d s t : ℝ)
    (hs : a*s = d*(s-1)) (ht : c*t = b*(t-1))
    (h : 0 < comparisonScore a c s t) : c*d < a*b := by
  unfold comparisonScore at h
  rw [← signed_comparison a b c d s t hs ht, mul_assoc, ← pow_two] at h
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
    (sq_nonneg _))) h

/-- A signed three-cycle of actual mixed crossing times is impossible. -/
theorem sweep_forbids_cycle (a b c u v w s t i j k l : ℝ)
    (hs : a*s = v*(s-1)) (ht : b*t = u*(t-1))
    (hi : b*i = w*(i-1)) (hj : c*j = v*(j-1))
    (hk : c*k = u*(k-1)) (hl : a*l = w*(l-1))
    (h₁ : 0 < comparisonScore a b s t) (h₂ : 0 < comparisonScore b c i j) :
    ¬ 0 < comparisonScore c a k l := by
  intro h₃
  have h₁' := score_positive a u b v s t hs ht h₁
  have h₂' := score_positive b v c w i j hi hj h₂
  have h₃' := score_positive c w a u k l hk hl h₃
  exact (lt_asymm (lt_trans h₂' h₁')) h₃'

/-- In the chart sending the two pencil centers to the coordinate directions,
this linear form is the original wire joining the reciprocal mixed points. -/
def axisValue (u v U V x y z : ℝ) : ℝ :=
  (v-V)*x + (u-U)*y + (U*V-u*v)*z

theorem axis_hits_reciprocal (u v U V : ℝ) :
    axisValue u v U V U v 1 = 0 ∧ axisValue u v U V u V 1 = 0 := by
  constructor <;> unfold axisValue <;> ring

/-- The common point of two reciprocal joining wires lies on the third.
Homogeneous coordinates include points at infinity. -/
theorem forced_third_wire (a b c d e f x y z : ℝ)
    (h₁ : axisValue a b c d x y z = 0) (h₂ : axisValue c d e f x y z = 0) :
    axisValue a b e f x y z = 0 := by
  unfold axisValue at *
  linear_combination h₁ + h₂

end SweepOrder
