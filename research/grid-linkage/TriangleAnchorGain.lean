import ConicDiagonal

namespace TriangleAnchorGain

variable {K : Type*} [Field K]

/-- B and C are anchors on yz and zx. Their homogeneous representatives
Z-bY and Z-aX have difference bY-aX, including an intersection at infinity. -/
theorem chord_meets_base {V : Type*} [AddCommGroup V] [Module K V]
    (x y z : V) (a b : K) :
    (z - a • x) - (z - b • y) = b • y - a • x := by abel

theorem directed_product (a b d : K) (hb : b ≠ 0)
    (ha1 : 1-a ≠ 0) (hb1 : 1-b ≠ 0) :
    d * (((1-b)⁻¹) / (1-(1-b)⁻¹)) * ((1-(1-a)⁻¹) / (1-a)⁻¹) = a*d/b := by
  have h : 1-(1-b)⁻¹ ≠ 0 := by
    intro eq
    have e := sub_eq_zero.mp eq
    field_simp [hb1] at e
    exact hb (by linear_combination -e)
  field_simp [ha1,hb1,h,hb]
  ring

/-- Restrict an affine quadratic to a line of fixed direction. -/
def quad (A B C D E F u v : K) := A*u^2 + B*u*v + C*v^2 + D*u + E*v + F

theorem second_root (A B C D E F u v h k t : K)
    (ht : t ≠ 0) (hn : A*h^2+B*h*k+C*k^2 ≠ 0)
    (on1 : quad A B C D E F u v = 0)
    (on2 : quad A B C D E F (u+t*h) (v+t*k) = 0) :
    t = -(2*A*h*u + B*(u*k+v*h) + 2*C*v*k + D*h + E*k) /
      (A*h^2+B*h*k+C*k^2) := by
  apply (eq_div_iff hn).2
  apply mul_left_cancel₀ ht
  unfold quad at on1 on2
  linear_combination on2 - on1

end TriangleAnchorGain
