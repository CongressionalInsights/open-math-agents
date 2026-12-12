import Mathlib

/-!
# Nullity via the squared entries of the difference from the identity
-/

namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section

variable {X R : Type} [Fintype X] [Fintype R] {A : X → R → ℝ}

def solutions (A : X → R → ℝ) : Submodule ℝ (EuclideanSpace ℝ X) where
  carrier := {x | ∀ r, ∑ j, A j r * x j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy r
    change ∑ j, A j r * (x j + y j) = 0
    simp only [mul_add,sum_add_distrib,hx r,hy r,zero_add]
  smul_mem' := by
    intro c x hx r
    change ∑ j, A j r * (c*x j) = 0
    simp only [mul_left_comm (A _ _) c,←mul_sum,hx r,mul_zero]

def gramError (A : X → R → ℝ) (i j : X) :=
  (if i = j then (1:ℝ) else 0) - ∑ r, A i r * A j r

lemma fixed (x : solutions A) (i : X) : ∑ j, gramError A i j * x.val j = x.val i := by
  have e : ∀ r, ∑ j, A j r * x.val j = 0 := x.property
  simp only [gramError,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,e,mul_zero,sum_const_zero,sub_zero]

omit [Fintype R] in
lemma l2_square (x : EuclideanSpace ℝ X) : ‖x‖^2 = ∑ i, (x i)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]

theorem kernel_le (A : X → R → ℝ) :
    (finrank ℝ (solutions A) : ℝ) ≤ ∑ i, ∑ j, gramError A i j ^ 2 := by
  let b := stdOrthonormalBasis ℝ (solutions A)
  let v := (solutions A).subtypeₗᵢ ∘ b
  have ort : Orthonormal ℝ v := ((solutions A).subtypeₗᵢ.orthonormal_comp_iff).mpr b.orthonormal
  have one (k) : ∑ i, (v k i)^2 = 1 := by rw [←l2_square,ort.norm_eq_one,one_pow]
  have low (i) : (∑ k, (v k i)^2) ≤ ∑ j, gramError A i j ^2 := by
    let u : EuclideanSpace ℝ X := WithLp.toLp 2 (gramError A i)
    have a (k) : inner ℝ (v k) u = v k i := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
      exact (sum_congr rfl (fun j _ => mul_comm _ _)).trans (fixed (b k) i)
    have z := ort.sum_inner_products_le (s := univ) u
    rw [l2_square u] at z
    simp only [a,Real.norm_eq_abs,sq_abs] at z
    exact z
  refine le_trans ?_ (sum_le_sum (fun i _ => low i))
  rw [sum_comm]
  simp only [one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,le_refl]

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.kernel_le
