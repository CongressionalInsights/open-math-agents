import TiltedSlices

/-!
# Differentiating along the fibers of the sheared projection
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open MvPolynomial

variable {F : Form} {d : ℕ} {h u v t : ℝ}

/-- The support argument also occurs in Regularize. -/
lemma partial_le (i : Fin 2) (P : Form) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  have c := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at c
  have w : m + Finsupp.single i 1 ∈ P.support := mem_support_iff.mpr
    (fun z => c (by rw [z,zero_mul]))
  have add : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  exact (Nat.le_succ _).trans (add.symm.trans_le (le_totalDegree w))

def diff (h : ℝ) (F : Form) := pderiv 1 F - C h*pderiv 0 F

lemma diff_le (h : ℝ) (F : Form) : (diff h F).totalDegree ≤ F.totalDegree := by
  refine (totalDegree_sub ..).trans (max_le (partial_le ..) ((totalDegree_mul ..).trans ?_))
  rw [totalDegree_C,zero_add]
  exact partial_le ..

lemma iterated_low (h : ℝ) (F : Form) (i : ℕ) :
    ((diff h)^[i] F).totalDegree ≤ F.totalDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (diff_le ..).trans ih

lemma derivative_slice (h t : ℝ) (F : Form) :
    Polynomial.derivative (slice h t F) = slice h t (diff h F) := by
  unfold slice diff
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add,map_sub,map_mul] at *
    rw [hp,hq]
    ring
  | mul_X p i ih =>
    simp only [map_sub,map_mul] at ih
    fin_cases i <;>
      simp only [Fin.zero_eta,Fin.mk_one,pderiv_X_self,
        pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),Derivation.leibniz,
        smul_eq_mul,map_add,map_sub,map_mul,map_zero,map_one,Polynomial.derivative_mul,
        ih,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
        Polynomial.derivative_X,Polynomial.derivative_C,aeval_C,Polynomial.algebraMap_eq] <;>
      ring

lemma iterated_slice (h t : ℝ) (F : Form) (i : ℕ) :
    Polynomial.derivative^[i] (slice h t F) = slice h t ((diff h)^[i] F) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,derivative_slice]

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.iterated_low
#print axioms OrchardRoots.OneCurve.iterated_slice
