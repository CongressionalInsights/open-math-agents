import Std

namespace Erdos101FourthPoint

open Lean.Grind

variable {K : Type} [Field K]

def residual (u v a b : K) : K :=
  (u-a)*(u-b)*(u+a+b) - (u*u*u-v)

def signedArea (a b u v : K) : K :=
  (b-a)*(v-a*a*a) - (b*b*b-a*a*a)*(u-a)

theorem secant_identity (a b u v : K) :
    signedArea a b u v = (b-a)*residual u v a b := by
  unfold signedArea residual
  grind

theorem fourth_point_iff (a b u v : K) (hab : a ≠ b) :
    signedArea a b u v = 0 ↔ residual u v a b = 0 := by
  rw [secant_identity]
  constructor
  · intro h
    rcases Field.of_mul_eq_zero h with h | h
    · grind
    · exact h
  · intro h
    rw [h, Semiring.mul_zero]

theorem third_point_iff (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    signedArea a b c (c*c*c) = 0 ↔ a+b+c = 0 := by
  rw [fourth_point_iff a b c (c*c*c) hab]
  unfold residual
  constructor
  · intro h
    have hz : ((c-a)*(c-b))*(c+a+b) = 0 := by grind
    rcases Field.of_mul_eq_zero hz with h₁ | h₂
    · rcases Field.of_mul_eq_zero h₁ with h₃ | h₃ <;> grind
    · grind
  · intro h
    have hz : c+a+b = 0 := by grind
    rw [hz, Semiring.mul_zero]
    grind

end Erdos101FourthPoint
