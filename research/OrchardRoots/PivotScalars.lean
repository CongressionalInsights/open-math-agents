import TestList

/-!
# The number of scalar tests can be bounded by the dimension of the motion space
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance Module
open scoped Classical
noncomputable section


variable {I J V : Type} {r : ℕ}

section
variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

lemma select_tests (f : J → V →ₗ[ℝ] ℝ) (r : ℕ) (W : Submodule ℝ V)
    (rank : finrank ℝ W ≤ r) :
    ∃ B : Finset J, B.card ≤ r ∧ ∀ v ∈ W, (∀ j ∈ B, f j v = 0) → ∀ j, f j v = 0 := by
  induction r generalizing W with
  | zero =>
    have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero rank)
    refine ⟨∅,le_refl _,?_⟩
    intro v hv _ j
    rw [eq,Submodule.mem_bot] at hv
    rw [hv,map_zero]
  | succ r ih =>
    by_cases h : ∀ v ∈ W, ∀ j, f j v = 0
    · exact ⟨∅,Nat.zero_le _,fun v hv _ => h v hv⟩
    push Not at h
    obtain ⟨v,hv,j,nz⟩ := h
    have lt : W ⊓ LinearMap.ker (f j) < W := lt_of_le_not_ge inf_le_left
      (fun e => nz (LinearMap.mem_ker.mp (e hv).2))
    have few := (Submodule.finrank_lt_finrank_of_lt lt).trans_le rank
    obtain ⟨B,b,k⟩ := ih _ (Nat.le_of_lt_succ few)
    refine ⟨insert j B,(card_insert_le ..).trans (Nat.add_le_add_right b 1),?_⟩
    intro u hu zero
    exact k u ⟨hu,LinearMap.mem_ker.mpr (zero _ (mem_insert_self ..))⟩
      (fun a ha => zero a (mem_insert_of_mem ha))

lemma short_list [Nonempty J] (f : J → V →ₗ[ℝ] ℝ) (W : Submodule ℝ V)
    (rank : finrank ℝ W ≤ r) :
    ∃ b : Fin r → J, ∀ v ∈ W, (∀ i, f (b i) v = 0) → ∀ j, f j v = 0 := by
  obtain ⟨B,n,k⟩ := select_tests f r W rank
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin r) by simpa)
  let a : J := Classical.arbitrary _
  let b : Fin r → J := Function.extend i Subtype.val (fun _ => a)
  have q (j : B) : b (i j) = j.val := i.injective.extend_apply _ _ j
  refine ⟨b,fun v hv h => k v hv ?_⟩
  intro j hj
  have e := h (i ⟨j,hj⟩)
  rw [q] at e
  exact e

end

def readAt (j : I × Fin 2) : (I → P) →ₗ[ℝ] ℝ where
  toFun u := atPt (u j.1) j.2
  map_add' u v := by rcases j with ⟨i,b⟩; fin_cases b <;> rfl
  map_smul' c u := by rcases j with ⟨i,b⟩; fin_cases b <;> rfl

def Drawn (x : I → P) (B : Finset I) (y : J → ℝ) :=
  ∀ j, ∃ a ∈ B, ∃ b, y j = atPt (x a) b

theorem small_basis [Fintype I] (x : I → P) (B : Finset I) (ne : B.Nonempty)
    (W : Submodule ℝ (I → P)) (rank : finrank ℝ W ≤ r) :
    ∃ y : Fin r → ℝ, Drawn x B y ∧ ∀ u ∈ W, Frozen x y u → ∀ a ∈ B, u a = 0 := by
  have : Nonempty ↥B := nonempty_coe_sort.mpr ne
  let f := fun j : ↥B × Fin 2 => readAt ((j.1:I),j.2)
  obtain ⟨b,k⟩ := short_list f W rank
  let y := fun j => atPt (x (b j).1) (b j).2
  refine ⟨y,fun j => ⟨_,(b j).1.property,_,rfl⟩,?_⟩
  intro u hu fixed a ha
  have e := k u hu (fun i => fixed _ _ i rfl)
  exact Prod.ext (e (⟨a,ha⟩,0)) (e (⟨a,ha⟩,1))

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.small_basis
