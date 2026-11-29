import Mathlib

/-! Prune frame indices until each surviving side occurs often and its completing
mark owns many such sides. The incidence relations may be arbitrary. -/
namespace QuadranglePruning
open Finset
open scoped Classical

private theorem prune_labels {E L : Type*} (hit : L → E → Prop) (quota : L → ℕ)
    (labels : Finset L) (F : Finset E) :
    ∃ H ⊆ F, F.card ≤ H.card + ∑ i ∈ labels, quota i ∧
      ∀ i ∈ labels, (H.filter (hit i)).Nonempty → quota i ≤ (H.filter (hit i)).card := by
  classical
  induction labels using Finset.strongInductionOn generalizing F with
  | _ labels ih =>
    by_cases stable : ∀ i ∈ labels, (F.filter (hit i)).Nonempty →
        quota i ≤ (F.filter (hit i)).card
    · exact ⟨F,Subset.rfl,Nat.le_add_right ..,stable⟩
    push Not at stable
    obtain ⟨i,hi,_,low⟩ := stable
    let rest := F.filter fun e => ¬hit i e
    obtain ⟨H,subset,budget,good⟩ := ih (labels.erase i) (erase_ssubset hi) rest
    have parts := card_filter_add_card_filter_not (s := F) (hit i)
    change (F.filter (hit i)).card + rest.card = F.card at parts
    refine ⟨H,subset.trans (filter_subset ..),?_,?_⟩
    · rw [← add_sum_erase _ _ hi]
      omega
    · intro j hj active
      by_cases eq : j = i
      · subst j
        obtain ⟨e,he⟩ := active
        obtain ⟨he,hits⟩ := mem_filter.mp he
        exact ((mem_filter.mp (subset he)).2 hits).elim
      · exact good j (mem_erase.mpr ⟨eq,hj⟩) active

/-- At a cost of h per possible side and s*U per possible completing mark,
keep only sides with h frame completions. Each used completing mark occurs in
at least s*U frame indices and completes at least s surviving sides. -/
theorem dense_shared_sides {E I V : Type*}
    (F : Finset E) (sides : Finset I) (marks : Finset V)
    (side : I → E → Prop) (owner : I → V) (h s U : ℕ) (positive : 0 < U)
    (cap : ∀ i ∈ sides, (F.filter (side i)).card ≤ U) :
    let uses (v : V) (e : E) := ∃ i ∈ sides, owner i = v ∧ side i e
    ∃ H ⊆ F, F.card ≤ H.card + sides.card*h + marks.card*(s*U) ∧
      (∀ i ∈ sides, (H.filter (side i)).Nonempty → h ≤ (H.filter (side i)).card) ∧
      ∀ v ∈ marks, (H.filter (uses v)).Nonempty →
        s*U ≤ (H.filter (uses v)).card ∧
        s ≤ (sides.filter fun i => owner i = v ∧ (H.filter (side i)).Nonempty).card := by
  classical
  intro uses
  let hit : I ⊕ V → E → Prop := Sum.elim side uses
  let quota : I ⊕ V → ℕ := Sum.elim (fun _ => h) (fun _ => s*U)
  obtain ⟨H,sub,budget,good⟩ := prune_labels hit quota (sides.disjSum marks) F
  refine ⟨H,sub,?_,fun i hi => good (.inl i) (inl_mem_disjSum.mpr hi),?_⟩
  · simpa [quota,sum_disjSum,Nat.add_assoc] using budget
  · intro v hv active
    have eq : @Finset.filter E (hit (.inr v)) (fun e => Classical.propDecidable (hit (.inr v) e)) H =
        H.filter (uses v) := by exact filter_congr_decidable H (uses v) (fun e => Classical.propDecidable (uses v e))
    have test := good (.inr v) (inr_mem_disjSum.mpr hv)
    rw [eq] at test
    have freq : s*U ≤ (H.filter (uses v)).card := test active
    refine ⟨freq,?_⟩
    let T := sides.filter fun i => owner i = v ∧ (H.filter (side i)).Nonempty
    have cover : H.filter (uses v) ⊆ T.biUnion (fun i => H.filter (side i)) := by
      intro e he
      obtain ⟨he,i,hi,own,inc⟩ := mem_filter.mp he
      have mem : e ∈ H.filter (side i) := mem_filter.mpr ⟨he,inc⟩
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,own,e,mem⟩,mem⟩
    have bound : (H.filter (uses v)).card ≤ T.card*U := by
      calc
        _ ≤ _ := card_le_card cover
        _ ≤ ∑ i ∈ T, (H.filter (side i)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ T, U := sum_le_sum fun i hi =>
          (card_le_card (filter_subset_filter _ sub)).trans (cap i (mem_filter.mp hi).1)
        _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right (freq.trans bound) positive

end QuadranglePruning
#print axioms QuadranglePruning.dense_shared_sides
