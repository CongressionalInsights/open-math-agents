import OMAReductions.R_Green69_green_69_R1

/-! The finite sampling step of the exact-three reduction of Green's Problem 69. -/

-- Credit: @CongressionalInsights
open Finset
open scoped Classical

/-- Average over all subsets of A. Off the designated support, every mark
can be chosen freely. No independence between different indices is needed. -/
theorem OMA.solution : OMA.R_Green69_green_69_R1.H1 := by
  classical
  intro V I _ A E block want k spec
  let D := A.powerset
  let hit (e : I) (R : Finset V) := R ∩ block e = want e
  have freq (e) (he : e ∈ E) : D.card ≤ 2^k * (D.filter (hit e)).card := by
    obtain ⟨hw,hb,_,hk⟩ := spec e he
    let free := (A \ block e).powerset
    have restore (s) (hs : s ∈ free) : (s ∪ want e) \ block e = s := by
      have hsub := mem_powerset.mp hs
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,n⟩ => h.resolve_right (fun t => n (hw t)),
        fun h => ⟨Or.inl h,(mem_sdiff.mp (hsub h)).2⟩⟩
    have size : free.card ≤ (D.filter (hit e)).card := by
      apply card_le_card_of_injOn (fun s => s ∪ want e)
      · intro s hs
        have hsub := mem_powerset.mp hs
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hsub.trans sdiff_subset) (hw.trans hb)),?_⟩
        ext x
        simp only [mem_inter,mem_union]
        exact ⟨fun ⟨h,b⟩ => h.resolve_left (fun t => (mem_sdiff.mp (hsub t)).2 b),
          fun h => ⟨Or.inr h,hw h⟩⟩
      · intro s hs t ht eq
        exact (restore s hs).symm.trans ((congrArg (fun z => z \ block e) eq).trans (restore t ht))
    calc
      D.card = 2^(block e).card * free.card := by
        simp only [D,free,card_powerset,← pow_add,card_sdiff_of_subset hb]
        rw [Nat.add_sub_of_le (card_le_card hb)]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) size
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := D) hit
  change (∑ e ∈ E, (D.filter (hit e)).card) = ∑ R ∈ D, (E.filter fun e => hit e R).card at dbl
  have h₁ := sum_le_sum freq
  rw [← mul_sum, dbl, mul_sum] at h₁
  by_contra! no
  have h₂ := sum_lt_sum_of_nonempty (show D.Nonempty from ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
    (fun R hR => no R (mem_powerset.mp hR))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h₁ h₂
  change (∑ R ∈ D, 2^k * (E.filter fun e => hit e R).card) < D.card * E.card at h₂
  rw [Nat.mul_comm D.card] at h₂
  exact (not_lt_of_ge h₁) h₂
