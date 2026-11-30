import Mathlib

namespace ConicDiagonal

variable {K : Type*} [Field K]
abbrev V (K : Type*) := Fin 3 → K

def cross (p q : V K) : V K :=
  ![p 1*q 2-p 2*q 1, p 2*q 0-p 0*q 2, p 0*q 1-p 1*q 0]

def bracket (p q a : V K) : K :=
  cross p q 0*a 0 + cross p q 1*a 1 + cross p q 2*a 2

/-- The diagonal of the two-pencil intersection map, in homogeneous coordinates. -/
theorem diagonal (p q a : V K) :
    cross (cross p a) (cross q a) = bracket p q a • a := by
  ext i
  fin_cases i <;> simp [cross, bracket] <;> ring

theorem diagonal_equation (d : ℕ) (f : V K → K)
    (hom : ∀ t v, f (t • v) = t^d * f v) (p q a : V K) :
    f (cross (cross p a) (cross q a)) = (bracket p q a)^d * f a := by
  rw [diagonal, hom]

def point (s t : K) : V K := ![s^2,s*t,t^2]
def quad (p : V K) : K := p 1^2 - p 0*p 2
def polar (p x : V K) : K := 2*p 1*x 1 - p 0*x 2 - p 2*x 0

theorem secant_equation (p x : V K) (s t : K) :
    bracket p x (point s t) =
      cross p x 0*s^2 + cross p x 1*s*t + cross p x 2*t^2 := by
  simp [bracket,point]; ring

theorem secant_discriminant (p x : V K) :
    cross p x 1^2 - 4*cross p x 0*cross p x 2 =
      polar p x^2 - 4*quad p*quad x := by
  simp [cross,polar,quad]; ring

end ConicDiagonal
