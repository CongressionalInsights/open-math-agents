import Substitute

/-!
# One fixed finite rule for all ordered solutions of an equation
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open MvPolynomial

variable {r : ℕ} {F : Model r} {w : Fin r → ℚ} {A Z : Finset ℝ}

def words (r : ℕ) (A : Finset ℝ) : Finset (Fin r → ℝ) :=
  Fintype.piFinset (fun _ => insert 0 A)

def rule (F : Model r) (w : Fin r → ℚ) (A : Finset ℝ) : Finset ℝ :=
  (words r A).biUnion fun u =>
    univ.biUnion fun i => (test F (singleVar w u i)).roots.toFinset

lemma rule_le (F : Model r) :
    ∃ D : ℕ, ∀ (w : Fin r → ℚ) (A : Finset ℝ),
      (rule F w A).card ≤ (A.card+1)^r*(r*D) := by
  obtain ⟨D,d⟩ := test_bound F
  refine ⟨D,fun w A => ?_⟩
  have b (u : Fin r → ℝ) (i : Fin r) :
      (test F (singleVar w u i)).roots.toFinset.card ≤ D := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (d _ ?_))
    intro j
    unfold singleVar
    split_ifs <;> simp
  have n : (words r A).card ≤ (A.card+1)^r := by
    rw [words,Fintype.card_piFinset]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod' (s := (univ : Finset (Fin r))) (fun _ _ => card_insert_le 0 A))
  unfold rule
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => r*D)
    (fun u _ => card_biUnion_le.trans ((sum_le_sum (fun i _ => b u i)).trans ?_))).trans ?_)
  · simp [smul_eq_mul]
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ n

lemma rule_mono (sub : A ⊆ Z) : rule F w A ⊆ rule F w Z := by
  refine biUnion_subset_biUnion_of_subset_left _ ?_
  intro u hu
  apply Fintype.mem_piFinset.mpr
  intro j
  exact insert_subset_insert 0 sub (Fintype.mem_piFinset.mp hu j)

lemma rule_hit {v : Fin r → ℝ} (nz : aeval (fun i => (w i : ℝ)) F ≠ 0)
    (zero : aeval v F = 0) :
    ∃ i : Fin r, ∀ A : Finset ℝ, (∀ j < i, v j ∈ A) → v i ∈ rule F w A := by
  obtain ⟨i,n,e⟩ := first_zero nz zero
  refine ⟨i,fun A h => ?_⟩
  let u (j) := if j < i then v j else (0:ℝ)
  have hu : u ∈ words r A := by
    apply Fintype.mem_piFinset.mpr
    intro j
    unfold u
    split
    · exact mem_insert_of_mem (h j ‹_›)
    exact mem_insert_self ..
  have eq : singleVar w u i = singleVar w v i := by
    funext j
    by_cases s : j < i <;> simp only [singleVar,u,s,if_true,if_false]
  refine mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨i,mem_univ _,?_⟩⟩
  rw [eq,Multiset.mem_toFinset,Polynomial.mem_roots n]
  exact e

end
end OrchardRoots.History

#print axioms OrchardRoots.History.rule_le
#print axioms OrchardRoots.History.rule_hit
