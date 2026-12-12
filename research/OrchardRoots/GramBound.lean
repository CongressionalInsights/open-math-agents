import GramNull

/-!
# A sparse overlap bound for the dimension of the solution space
-/

namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section

variable {X R : Type} [Fintype X] [Fintype R] {A : X → R → ℝ}

def Overlap (A : X → R → ℝ) (t : ℕ) :=
  ∀ i j, gramError A i j = 0 ∨ i ≠ j ∧ ∃ T : Finset R,
    T.card ≤ t ∧ ∀ r ∉ T, A i r * A j r = 0

omit [Fintype X] in
lemma small_entry {t : ℕ} (meet : Overlap A t) (i j : X) :
    gramError A i j ^ 2 ≤ t * ∑ r, (A i r)^2 * (A j r)^2 := by
  rcases meet i j with e|⟨ne,T,card,h⟩
  · rw [e,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have eq := sum_subset (subset_univ T) (fun r _ hn => h r hn)
  simp only [gramError,if_neg ne,zero_sub,neg_sq,← eq]
  have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun r => A i r*A j r)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mul_pow] at cs
  refine cs.trans (mul_le_mul (by exact_mod_cast card) ?_ (by positivity) (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

theorem nullity_bound {t : ℕ} {K N : ℝ} (meet : Overlap A t)
    (small : ∀ r, ∑ i, (A i r)^2 ≤ K) (total : ∑ r, ∑ i, (A i r)^2 = N) :
    (finrank ℝ (solutions A) : ℝ) ≤ t * K * N := by
  refine (kernel_le A).trans ?_
  refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => small_entry meet i j))) ?_
  have e (i : X) :
      (∑ j, (t:ℝ) * ∑ r, (A i r)^2 * (A j r)^2) =
      ∑ r, (t:ℝ) * ((A i r)^2 * ∑ j, (A j r)^2) := by
    simp only [←mul_sum]
    rw [sum_comm]
    simp only [←mul_sum]
  simp only [e]
  rw [sum_comm,←total,mul_sum]
  apply sum_le_sum
  intro r _
  rw [←mul_sum,←sum_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (small r) (by positivity)) (by positivity)

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.nullity_bound
