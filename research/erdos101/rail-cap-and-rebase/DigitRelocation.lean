import Mathlib

namespace DigitRelocation

/-- The three entries of the Gram matrix determine every required squared radius. -/
theorem gram_norm {d : ℕ} (R U : Fin d → ℝ) (a b : ℝ) :
    ∑ i, (a*R i+b*U i)^2 =
      a^2*(∑ i, (R i)^2)+2*a*b*(∑ i, R i*U i)+b^2*(∑ i, (U i)^2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Four scaled height vectors lie on the same affine line, coordinate by coordinate. -/
theorem four_heights (r u : ℝ) :
    5*u+(-1)*(5*u+6*r) = -6*r ∧
    5*u+5*(5*u+6*r) = 30*u+30*r ∧
    5*u+10*(5*u+6*r) = 55*u+60*r := by
  constructor
  · ring
  constructor <;> ring

private theorem quadratic_fiber {A B C K s t v : ℝ} (ha : A ≠ 0)
    (st : s ≠ t) (sv : s ≠ v) (tv : t ≠ v)
    (p : A*s^2+B*s+C=K) (q : A*t^2+B*t+C=K) (r : A*v^2+B*v+C=K) : False := by
  have f : (s-t)*(A*(s+t)+B)=0 := by linear_combination p-q
  have g : (s-v)*(A*(s+v)+B)=0 := by linear_combination p-r
  have h := (mul_eq_zero.mp f).resolve_left (sub_ne_zero.mpr st)
  have j := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr sv)
  have diff : A*(t-v)=0 := by linear_combination h-j
  exact (mul_ne_zero ha (sub_ne_zero.mpr tv)) diff

/-- A real sphere cuts every line of nonzero direction in at most two points. -/
theorem sphere_line {d : ℕ} (P V : Fin d → ℝ) (direction : ∃ i, V i ≠ 0)
    {s t v K : ℝ} (st : s ≠ t) (sv : s ≠ v) (tv : t ≠ v)
    (p : ∑ i, (P i+s*V i)^2=K) (q : ∑ i, (P i+t*V i)^2=K)
    (r : ∑ i, (P i+v*V i)^2=K) : False := by
  have formula (z : ℝ) : (∑ i, (P i+z*V i)^2) =
      (∑ i, (V i)^2)*z^2 + (2*(∑ i, P i*V i))*z + ∑ i, (P i)^2 := by
    have h := gram_norm P V 1 z
    simp only [one_mul, one_pow, mul_one] at h
    rw [h]
    ring
  obtain ⟨i,hi⟩ := direction
  have a : 0 < ∑ j, (V j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (V j)) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩
  rw [formula] at p q r
  exact quadratic_fiber a.ne' st sv tv p q r

end DigitRelocation
