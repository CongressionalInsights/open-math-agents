import TrimOrder

/-!
# A large fiber contributes many occurrences with a strict predecessor
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {S : Finset β} {T U : Finset α}
    {y : α → β} {B A : α → ℕ} {d g h k m n C J K : ℕ} {j l : α}

variable {f : α → β} {r : α → ℕ} {c : α → ℕ}

lemma first_price (u : U ⊆ T) (inj : ∀ l ∈ T, ∀ j ∈ T, f l = f j → r l = r j → l = j)
    (pay : ∀ l ∈ T, (T.filter fun j => f j = f l ∧ r j < r l).card ≤ c l)
    (p : β) :
    ((U.filter fun j => f j = p ∧ c j < k)).card ≤ k := by
  let V := U.filter fun j => f j = p ∧ c j < k
  rcases V.eq_empty_or_nonempty with z|a
  · change V.card ≤ k
    simp only [z,card_empty,Nat.zero_le]
  obtain ⟨l,e,max⟩ := exists_max_image V r a
  obtain ⟨el,eq,b⟩ := mem_filter.mp e
  have sub : V.erase l ⊆ T.filter fun j => f j = f l ∧ r j < r l := by
    intro j ej
    obtain ⟨ne,t⟩ := mem_erase.mp ej
    obtain ⟨h,i,_⟩ := mem_filter.mp t
    have same := i.trans eq.symm
    exact mem_filter.mpr ⟨u h,same,lt_of_le_of_ne (max _ t)
      (fun v => ne (inj _ (u h) _ (u el) same v))⟩
  have w := (card_le_card sub).trans_lt ((pay _ (u el)).trans_lt b)
  rw [card_erase_of_mem e] at w
  change V.card ≤ k
  omega

lemma key_budget (u : U ⊆ T) (inj : ∀ l ∈ T, ∀ j ∈ T, f l = f j → r l = r j → l = j)
    (pay : ∀ l ∈ T, (T.filter fun j => f j = f l ∧ r j < r l).card ≤ c l)
    (k : ℕ) : k*U.card ≤ k*((U.image f).card*k) + ∑ l ∈ T, c l := by
  let L := U.filter fun l => c l < k
  have a : L ⊆ U := filter_subset ..
  let G := fun p => U.filter fun j => f j = p ∧ c j < k
  have l : L.card ≤ (U.image f).card*k := by
    refine (card_le_card ?_).trans (card_biUnion_le_card_mul (U.image f) G _
      fun p _ => first_price u inj pay p)
    intro j ej
    obtain ⟨e,h⟩ := mem_filter.mp ej
    exact mem_biUnion.mpr ⟨f j,mem_image_of_mem _ e,mem_filter.mpr ⟨e,rfl,h⟩⟩
  have h : k*(U \ L).card ≤ ∑ j ∈ T, c j := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (sdiff_subset.trans u) (f := c))
    intro j ej
    obtain ⟨e,h⟩ := mem_sdiff.mp ej
    exact le_of_not_gt fun lt => h (mem_filter.mpr ⟨e,lt⟩)
  rw [←card_sdiff_add_card_eq_card a,mul_add,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left k l) h

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.first_price
#print axioms OrchardRoots.Vista.key_budget
