import OMAReductions.R_Green69_green_69_R1

-- Credit: @CongressionalInsights

/-! An unpinned reduction of exact-three extraction to low bidegree
agreement on a tripartite family of original lines with minimum degree. -/
namespace OMA.R_Green69_green_69_R1_H2_R1
open Finset Green69
open scoped Classical

/-- Produce a colored core in the original ambient family. -/
def H1 : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (δ : ℝ), 0 < δ →
    δ*(P.card : ℝ)^2 ≤ ((P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧
      (P.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3).card →
    ∃ (S : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (c : (ℝ × ℝ) → Fin 3),
      let η := δ/54
      S ⊆ P ∧ T ⊆ P ×ˢ P ∧
      (∀ e ∈ T, e.1 ≠ e.2 ∧ (P.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3 ∧
        ∀ p ∈ P, p ∈ line[ℝ,e.1,e.2] → p ∈ S ∧
          c p = (if p = e.1 then 0 else if p = e.2 then 1 else 2)) ∧
      η*(P.card : ℝ)^2 ≤ T.card ∧
      ∀ v ∈ S, η*P.card ≤ (T.filter fun e => v ∈ line[ℝ,e.1,e.2]).card

/-- Uniform bidegree-(3,3) agreement on actual adjacent pairs in two roles. -/
def H2 : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ β : ℝ, 0 < β ∧
    ∀ (P S : Finset (ℝ × ℝ)) (T : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (c : (ℝ × ℝ) → Fin 3),
      P.Nonempty → AtMostOnLine k P → (S ⊆ P ∧ T ⊆ P ×ˢ P ∧
      (∀ e ∈ T, e.1 ≠ e.2 ∧ (P.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3 ∧
        ∀ p ∈ P, p ∈ line[ℝ,e.1,e.2] → p ∈ S ∧
          c p = (if p = e.1 then 0 else if p = e.2 then 1 else 2)) ∧
      η*(P.card : ℝ)^2 ≤ T.card ∧
      ∀ v ∈ S, η*P.card ≤ (T.filter fun e => v ∈ line[ℝ,e.1,e.2]).card) →
    ∃ i j : Fin 3, i ≠ j ∧ ∃ E : Finset ((ℝ × ℝ) × (ℝ × ℝ)),
      E ⊆ (S.filter fun p => c p = i) ×ˢ (S.filter fun p => c p = j) ∧
      (∀ e ∈ E, ∃ t ∈ T, e.1 ∈ line[ℝ,t.1,t.2] ∧ e.2 ∈ line[ℝ,t.1,t.2]) ∧
      β*(P.card : ℝ)^2 ≤ E.card ∧ ∃ H : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℝ),
      H ≠ 0 ∧ H.totalDegree ≤ 3 ∧ (∀ m ∈ H.support, (H.coeff m).totalDegree ≤ 3) ∧
      ∀ e ∈ E, MvPolynomial.eval ![e.2.1,e.2.2]
        (MvPolynomial.map (MvPolynomial.eval ![e.1.1,e.1.2]) H) = 0

/-- Extract a cubic in one role from a dense nonzero endpoint equation. -/
def H3 : Prop :=
  ∀ (A B P : Finset (ℝ × ℝ)) (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (β : ℝ),
    Disjoint A B → A ∪ B ⊆ P → P.Nonempty → E ⊆ A ×ˢ B →
    β*(P.card : ℝ)^2 ≤ E.card → ∀ H : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) ℝ),
    (H ≠ 0 ∧ H.totalDegree ≤ 3 ∧ (∀ m ∈ H.support, (H.coeff m).totalDegree ≤ 3) ∧
      ∀ e ∈ E, MvPolynomial.eval ![e.2.1,e.2.2]
        (MvPolynomial.map (MvPolynomial.eval ![e.1.1,e.1.2]) H) = 0) →
    ∃ U : Finset (ℝ × ℝ), (U ⊆ A ∨ U ⊆ B) ∧ β*P.card ≤ U.card ∧ OnCubic U

theorem main : H1 → H2 → H3 → OMA.R_Green69_green_69_R1.H2 := by
  classical
  intro core agree extract k δ hd
  obtain ⟨β,hβ,cert⟩ := agree k (δ/54) (by positivity)
  refine ⟨β,hβ,?_⟩
  intro P cap dense
  by_cases hp : P.Nonempty
  · obtain ⟨S,T,c,h⟩ := core P δ hd dense
    obtain ⟨i,j,ne,E,ends,_,many,H,hH⟩ := cert P S T c hp cap h
    let A := S.filter fun p => c p = i
    let B := S.filter fun p => c p = j
    have dis : Disjoint A B := disjoint_left.mpr fun _ a b =>
      ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
    have sub : A ∪ B ⊆ P := union_subset ((filter_subset ..).trans h.1) ((filter_subset ..).trans h.1)
    obtain ⟨U,side,sz,cub⟩ := extract A B P E β dis sub hp ends many H hH
    exact ⟨U,side.elim (fun s => s.trans (subset_union_left.trans sub))
      (fun s => s.trans (subset_union_right.trans sub)),sz,cub⟩
  · rw [not_nonempty_iff_eq_empty.mp hp]
    refine ⟨∅,Subset.rfl,by simp,1,one_ne_zero,by simp,by simp⟩

end OMA.R_Green69_green_69_R1_H2_R1
