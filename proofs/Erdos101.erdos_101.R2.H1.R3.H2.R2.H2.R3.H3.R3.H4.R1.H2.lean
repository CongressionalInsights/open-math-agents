import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R3_H4_R1

/-! A simultaneous two-side color class for a finite family of triples. -/

-- Credit: @CongressionalInsights

open Finset
open scoped Classical

/-- A bounded finite alphabet always has a fiber at least as large as its average. -/
theorem large_fiber {E C : Type*} [Fintype C] [Nonempty C] (T : Finset E) (color : E → C) :
    ∃ c : C, T.card ≤ (T.filter fun e => color e = c).card * Fintype.card C := by
  classical
  obtain ⟨c, _, hc⟩ := univ.exists_max_image (fun k => (T.filter fun e => color e = k).card)
    (univ_nonempty : (univ : Finset C).Nonempty)
  refine ⟨c, ?_⟩
  simpa using (card_le_mul_card_image_of_maps_to
    (s := T) (t := (univ : Finset C)) (f := color) (fun _ _ => mem_univ _) _ hc)

/-- Select a common color on each side, with an explicit bound on the loss. -/
theorem side_color_fiber {V C : Type} [Fintype C] [Nonempty C] (U : Finset (V × V × V))
    (A B : V → V → C) :
    ∃ T ⊆ U, U.card ≤ T.card * (Fintype.card C) ^ 2 ∧
      ∃ ca cb : C, ∀ e ∈ T, A e.1 e.2.2 = ca ∧ B e.2.1 e.2.2 = cb := by
  classical
  let f (e : V × V × V) := (A e.1 e.2.2, B e.2.1 e.2.2)
  obtain ⟨⟨ca, cb⟩, hc⟩ := large_fiber U f
  refine ⟨U.filter (fun e => f e = (ca, cb)), filter_subset _ _, ?_, ca, cb, ?_⟩
  · refine hc.trans_eq ?_
    rw [Fintype.card_prod, pow_two]
    apply congrArg (fun n : ℕ => n * (Fintype.card C * Fintype.card C))
    apply congrArg Finset.card
    ext e
    simp
  · intro e he
    exact Prod.mk.inj (mem_filter.mp he).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3_H3_R3_H4_R1.H2 := by
  intro V C _ _ U A B
  exact side_color_fiber U A B
