import Mathlib

/-! Rounding incidence frequencies to a cover of whole original carriers.
An item is a (carrier, role) incidence. The selected certificates are curves. -/
namespace FourPencilSampling
open Finset
open scoped Classical

variable {V C E : Type*}

/-- Some certificate covers at least a 1/k fraction of the remaining items. -/
private theorem choose_curve (U : Finset V) (D : Finset C) (hit : V → C → Prop) (k : ℕ)
    (hne : D.Nonempty) (freq : ∀ x ∈ U, D.card ≤ k * (D.filter (hit x)).card) :
    ∃ c ∈ D, U.card ≤ k * (U.filter fun x => hit x c).card := by
  classical
  have dbl := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := D) hit
  change (∑ x ∈ U, (D.filter (hit x)).card) = ∑ c ∈ D, (U.filter fun x => hit x c).card at dbl
  have h₁ := Finset.sum_le_sum freq
  rw [← Finset.mul_sum, dbl, Finset.mul_sum] at h₁
  by_contra! h
  have h₂ := Finset.sum_lt_sum_of_nonempty hne h
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h₁ h₂
  lia

theorem sample_items (U : Finset V) (D : Finset C) (hit : V → C → Prop) (k B : ℕ)
    (hne : D.Nonempty) (hk : 0 < k) (hu : U.card ≤ 4*B)
    (freq : ∀ x ∈ U, D.card ≤ k*(D.filter (hit x)).card) :
    ∃ H ⊆ D, H.card ≤ 8*k ∧ 2*(U.filter fun x => ∀ c ∈ H, ¬hit x c).card ≤ B := by
  classical
  let miss (H : Finset C) := U.filter fun x => ∀ c ∈ H, ¬hit x c
  have iterate (j : ℕ) : ∃ H ⊆ D, H.card ≤ j ∧
      (2*(miss H).card ≤ B ∨ 2*k*(miss H).card + j*B ≤ 2*k*U.card) := by
    induction j with
    | zero => exact ⟨∅,empty_subset _, by simp, Or.inr (by simp [miss])⟩
    | succ j ih =>
      obtain ⟨H,hH,hj,hstop⟩ := ih
      by_cases hdone : 2*(miss H).card ≤ B
      · exact ⟨H,hH,by omega,Or.inl hdone⟩
      obtain ⟨c,hc,hgain⟩ := choose_curve (miss H) D hit k hne
        (fun x hx => freq x (mem_filter.mp hx).1)
      have part : ((miss H).filter (fun x => hit x c)).card + (miss (insert c H)).card = (miss H).card := by
        have eq : miss (insert c H) = (miss H).filter fun x => ¬hit x c := by
          ext x; simp only [miss,mem_filter,forall_mem_insert]; tauto
        rw [eq]
        exact card_filter_add_card_filter_not ..
      refine ⟨insert c H,insert_subset hc hH,(card_insert_le ..).trans (by omega),Or.inr ?_⟩
      have bound := hstop.resolve_left hdone
      have hh := congrArg (fun z : ℕ => 2*k*z) part
      rw [Nat.mul_add] at hh
      rw [Nat.succ_mul]
      nlinarith
  obtain ⟨H,hH,hj,hm⟩ := iterate (8*k)
  refine ⟨H,hH,hj,hm.elim id ?_⟩
  intro h
  have ub := Nat.mul_le_mul_left (2*k) hu
  have zero : 2*k*(miss H).card = 0 := by nlinarith
  have : (miss H).card = 0 := by rcases Nat.mul_eq_zero.mp zero with he | he <;> omega
  change 2*(miss H).card ≤ B
  simp [this]

/-- Each retained carrier has all four marks covered. Frequency is only
assumed for the original family F supplied here. -/
theorem cover_whole_carriers (F : Finset E) (D : Finset C)
    (hit : E × Fin 4 → C → Prop) (k : ℕ) (hk : 0 < k) (hne : D.Nonempty)
    (freq : ∀ e ∈ F, ∀ i, D.card ≤ k*(D.filter (hit (e,i))).card) :
    ∃ H ⊆ D, H.card ≤ 8*k ∧
      F.card ≤ 2*(F.filter fun e => ∀ i, ∃ c ∈ H, hit (e,i) c).card := by
  classical
  let U := F ×ˢ (univ : Finset (Fin 4))
  obtain ⟨H,hH,hs,hmiss⟩ := sample_items U D hit k F.card hne hk
    (by simp [U,mul_comm]) (fun q hq => freq q.1 (mem_product.mp hq).1 q.2)
  refine ⟨H,hH,hs,?_⟩
  let missed := U.filter fun x => ∀ c ∈ H, ¬hit x c
  let ok (e : E) := ∀ i, ∃ c ∈ H, hit (e,i) c
  have sub : (F.filter fun e => ¬ok e) ⊆ missed.image Prod.fst := by
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    dsimp [ok] at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact mem_image.mpr ⟨(e,i),mem_filter.mpr ⟨mem_product.mpr ⟨he,mem_univ _⟩,hi⟩,rfl⟩
  have bad := (card_le_card sub).trans card_image_le
  have parts := card_filter_add_card_filter_not (s := F) ok
  change 2*missed.card ≤ _ at hmiss
  change F.card ≤ 2*(F.filter ok).card
  omega

end FourPencilSampling
#print axioms FourPencilSampling.cover_whole_carriers
