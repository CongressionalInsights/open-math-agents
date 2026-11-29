import Mathlib

/-! Finite-seed propagation under the zero-sum chord rule cannot leave the
rational span of the seeds. A proper span loses at least one grid coordinate. -/
namespace MatchingCore
open Finset Submodule
open scoped Classical

inductive ChordClosure {V : Type*} [AddCommGroup V] (S : Finset V) : V → Prop
  | seed {x} : x ∈ S → ChordClosure S x
  | third {x y z} : ChordClosure S x → ChordClosure S y → x+y+z = 0 → ChordClosure S z

theorem closure_span {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Finset V} {z : V}
    (h : ChordClosure S z) : z ∈ span ℚ (S : Set V) := by
  induction h with
  | seed h => exact subset_span h
  | @third x y z _ _ eq hx hy =>
    have hz : z = -(x+y) := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact eq
    rw [hz]
    exact neg_mem (add_mem hx hy)

theorem seed_budget (s : ℕ) (D : Finset ℚ) (S U : Finset (Fin (s+1) → ℚ))
    (size : S.card ≤ s) (inside : ∀ u ∈ U, ∀ i, u i ∈ D)
    (reachable : ∀ u ∈ U, ChordClosure S u) : U.card ≤ D.card^s := by
  classical
  let W := span ℚ (S : Set (Fin (s+1) → ℚ))
  have rank : Module.finrank ℚ W ≤ s := (finrank_span_finset_le_card S).trans size
  have proper : W ≠ ⊤ := by
    intro eq
    rw [eq] at rank
    simp at rank
  obtain ⟨j,hj⟩ : ∃ j : Fin (s+1), Pi.single j (1:ℚ) ∉ W := by
    by_contra! all
    apply proper
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin (s+1))).span_eq,span_le]
    rintro _ ⟨i,rfl⟩
    change (Pi.basisFun ℚ (Fin (s+1))) i ∈ W
    rw [Pi.basisFun_apply]
    exact all i
  let drop (u : Fin (s+1) → ℚ) (i : Fin s) := u (j.succAbove i)
  let box := Fintype.piFinset (fun _ : Fin s => D)
  have leBox : U.card ≤ box.card := by
    apply card_le_card_of_injOn drop
    · intro u hu
      exact Fintype.mem_piFinset.mpr fun i => inside u hu _
    · intro u hu v hv eq
      have away (i : Fin (s+1)) (hij : i ≠ j) : u i = v i := by
        obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hij
        exact congrFun eq t
      have diff : u-v = (u j-v j) • (Pi.single j (1:ℚ)) := by
        ext i
        by_cases h : i = j
        · subst i; simp
        · simp [Pi.single_eq_of_ne h,away i h]
      have mem : u-v ∈ W := W.sub_mem (closure_span (reachable u hu)) (closure_span (reachable v hv))
      rw [diff] at mem
      have equal : u j = v j := by
        by_contra h
        exact hj ((W.smul_mem_iff (sub_ne_zero.mpr h)).mp mem)
      funext i
      by_cases h : i = j
      · simpa [h] using equal
      · exact away i h
  simpa [box,Fintype.card_piFinset] using leBox
end MatchingCore
#print axioms MatchingCore.seed_budget
