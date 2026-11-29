import Mathlib

/-! Thin the original carriers so their finite sets of mixed witness crossings
are disjoint between carriers, keeping an explicit fraction. -/
namespace CrossingPacking
open Finset
open scoped Classical

theorem pack {E L : Type*} (labels : E → Finset L) (k r : ℕ) (F : Finset E)
    (size : ∀ f ∈ F, (labels f).card ≤ k)
    (load : ∀ z, (F.filter fun f => z ∈ labels f).card ≤ r) :
    ∃ H ⊆ F, F.card ≤ (1+k*r)*H.card ∧
      ∀ f ∈ H, ∀ g ∈ H, f ≠ g → Disjoint (labels f) (labels g) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with empty | ⟨f,hf⟩
    · subst F
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    let blocked := (labels f).biUnion fun z => F.filter fun g => z ∈ labels g
    let rest := F \ insert f blocked
    have cost : blocked.card ≤ k*r := by
      calc
        _ ≤ ∑ z ∈ labels f, (F.filter fun g => z ∈ labels g).card := card_biUnion_le
        _ ≤ ∑ _z ∈ labels f, r := sum_le_sum fun z _ => load z
        _ = (labels f).card*r := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (size f hf)
    have sub : rest ⊆ F := sdiff_subset
    have missing : f ∉ rest := by simp [rest]
    have strict := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => missing (e ▸ hf)⟩
    obtain ⟨H,hsub,budget,indep⟩ := ih rest strict (fun g hg => size g (sub hg))
      (fun z => (card_le_card (filter_subset_filter _ sub)).trans (load z))
    have absent : f ∉ H := fun h => missing (hsub h)
    have separated (g) (hg : g ∈ H) : Disjoint (labels f) (labels g) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have h := (mem_sdiff.mp (hsub hg)).2
      exact h (mem_insert_of_mem (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨sub (hsub hg),hz'⟩⟩))
    have count : F.card ≤ rest.card + (1+k*r) := by
      have bound := card_le_card (show F ⊆ rest ∪ insert f blocked by
        intro g hg
        by_cases h : g ∈ insert f blocked
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hg,h⟩))
      have unionBound := card_union_le rest (insert f blocked)
      have ins := card_insert_le f blocked
      omega
    refine ⟨insert f H,insert_subset hf (hsub.trans sub),?_,?_⟩
    · rw [card_insert_of_notMem absent,Nat.mul_succ]
      omega
    · intro a ha b hb ne
      rcases mem_insert.mp ha with eqA | inA
      · subst a
        exact separated b ((mem_insert.mp hb).resolve_left ne.symm)
      · rcases mem_insert.mp hb with eqB | inB
        · subst b
          exact (separated a inA).symm
        · exact indep a inA b inB ne

end CrossingPacking
#print axioms CrossingPacking.pack
