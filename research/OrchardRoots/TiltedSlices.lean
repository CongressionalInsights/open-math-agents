import Mathlib

/-!
# Degree bounds for testing a curve in a sheared chart
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open MvPolynomial
abbrev Form := MvPolynomial (Fin 2) ℝ

variable {F : Form} {d : ℕ} {h u v t : ℝ}

lemma linear_degree (P : Form) (g : Fin 2 → Polynomial ℝ)
    (low : ∀ i, (g i).natDegree ≤ 1) :
    (aeval g P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro m hm
  rw [aeval_monomial]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq,Polynomial.natDegree_C,zero_add]
  exact (Polynomial.natDegree_prod_le ..).trans ((sum_le_sum (fun i _ =>
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (low i)).trans_eq
      (mul_one _)))).trans (le_totalDegree hm))

lemma eval_slice (P : Form) (g : Fin 2 → Polynomial ℝ) (x : ℝ) :
    Polynomial.eval x (aeval g P) = eval (fun i => Polynomial.eval x (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,map_mul];simp

def slice (h t : ℝ) (F : Form) : Polynomial ℝ :=
  aeval ![Polynomial.C t-Polynomial.C h*Polynomial.X,Polynomial.X] F

def probe (h u v : ℝ) (F : Form) : Polynomial ℝ :=
  let y := Polynomial.C u-Polynomial.C v*Polynomial.X
  aeval ![Polynomial.X-Polynomial.C h*y,y] F

lemma low_slice (h t : ℝ) (F : Form) :
    (slice h t F).natDegree ≤ F.totalDegree := by
  refine linear_degree _ _ ?_
  intro i
  fin_cases i
  · refine (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  simp

lemma low_probe (h u v : ℝ) (F : Form) :
    (probe h u v F).natDegree ≤ F.totalDegree := by
  let y := Polynomial.C u-Polynomial.C v*Polynomial.X
  have z : y.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le ..).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  refine linear_degree _ _ ?_
  intro i
  fin_cases i
  · refine (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C,zero_add] using z)
  exact z

lemma slice_value (h t y : ℝ) (F : Form) :
    (slice h t F).eval y = eval ![t-h*y,y] F := by
  unfold slice
  rw [eval_slice]
  congr 2
  funext i
  fin_cases i <;> simp

lemma probe_value (h u v t : ℝ) (F : Form) :
    (probe h u v F).eval t = (slice h t F).eval (u-v*t) := by
  unfold probe
  rw [eval_slice,slice_value]
  congr 2
  funext i
  fin_cases i <;> simp

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.linear_degree
#print axioms OrchardRoots.OneCurve.low_slice
#print axioms OrchardRoots.OneCurve.low_probe
#print axioms OrchardRoots.OneCurve.probe_value
