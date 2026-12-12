import BlockScale

/-!
# Normalize each pair of columns and track its row norms
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

variable {R : Type} [Fintype R] {f : R → Vector2} {w : R → ℝ} {E : Finset R} {d : ℕ}

def Orthogonal (b : R → Vector2) :=
  (∑ r, (b r).1 ^ 2) = 1 ∧ (∑ r, (b r).1 * (b r).2) = 0 ∧
    (∑ r, (b r).2 ^ 2) = 1

def sqLen (x : Vector2) := x.1 ^ 2 + x.2 ^ 2

def shifted (f : R → Vector2) (w : R → ℝ) (a b c : ℝ) (r : R) : Vector2 :=
  (a * (Real.sqrt (w r) * (f r).1), b * (Real.sqrt (w r) * ((f r).2 - c*(f r).1)))

omit [Fintype R] in
lemma square_step (g : good w) (a b c : ℝ) (r s : R) :
    area (shifted f w a b c r) (shifted f w a b c s)^2 = (a*b)^2 * entry f w r s := by
  have e : area (shifted f w a b c r) (shifted f w a b c s) =
      a*b*((Real.sqrt (w r) * Real.sqrt (w s)) * area (f r) (f s)) := by
    unfold area shifted
    ring
  rw [e,mul_pow,mul_pow,mul_pow (Real.sqrt _ * _),mul_pow (Real.sqrt _),
    Real.sq_sqrt (g _).1.le,Real.sq_sqrt (g _).1.le]
  rfl

lemma area_sum {b : R → Vector2} (h : Orthogonal b) (x : Vector2) :
    (∑ s, area x (b s)^2) = sqLen x := by
  have e (s : R) : area x (b s)^2 = x.2^2*(b s).1^2 + x.1^2*(b s).2^2 -
      2*x.1*x.2*((b s).1*(b s).2) := by unfold area;ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,h.1,h.2.1,h.2.2,sqLen]
  ring

lemma row_ratio {a b c : ℝ} (g : good w) (mp : 0 < mass f w)
    (h : Orthogonal (shifted f w a b c)) (r : R) :
    sqLen (shifted f w a b c r) = loss f w r / mass f w := by
  have eq (s : R) : sqLen (shifted f w a b c s) = (a*b)^2 * loss f w s := by
    rw [← area_sum h]
    unfold loss
    rw [mul_sum]
    exact sum_congr rfl (fun t _ => square_step g a b c s t)
  have tot : 2 = (a*b)^2 * ∑ s, loss f w s := by
    have u := sum_congr (s₁ := univ) rfl (fun s _ => eq s)
    rw [←mul_sum] at u
    rw [←u]
    simp only [sqLen,sum_add_distrib,h.1,h.2.2]
    norm_num
  have id : (a*b)^2 * mass f w = 1 := by
    unfold mass
    linarith only [tot]
  rw [eq,eq_div_iff mp.ne',mul_right_comm,id,one_mul]

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.row_ratio
