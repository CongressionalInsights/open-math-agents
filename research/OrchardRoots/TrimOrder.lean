import MonotonePairs

/-!
# Removing a short tail in each class to put two orders in agreement
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} [DecidableEq β] {S : Finset β} {T U : Finset α}
    {y : α → β} {B A : α → ℕ} {d g h k m n C J K : ℕ} {j l : α}

def Absent (y : α → β) (B A : α → ℕ) (l j : α) :=
  y j = y l ∧ B l < B j ∧ A j < A l

def Price (T : Finset α) (y : α → β) (B A : α → ℕ) (d : ℕ) :=
  ∀ l ∈ T, (T.filter (Absent y B A l)).card ≤ d

def clean (T : Finset α) (y : α → β) (B A : α → ℕ) :=
  T.filter fun j => ¬∃ l ∈ T, Absent y B A l j

def patch (T : Finset α) (y : α → β) (B A : α → ℕ) (p : β × ℕ) :=
  (T \ clean T y B A).filter fun j => (y j, A j) = p

lemma patch_cost (cheap : Price T y B A d) (p : β × ℕ) :
    (patch T y B A p).card ≤ d := by
  let F := T.filter fun l => y l = p.1 ∧ p.2 < A l
  have step : ∀ j ∈ patch T y B A p, ∃ l ∈ F, B l < B j := by
    intro j ej
    obtain ⟨u,rfl⟩ := mem_filter.mp ej
    obtain ⟨e,r⟩ := mem_sdiff.mp u
    obtain ⟨l,el,eq,lt,less⟩ := Classical.byContradiction
      (fun k => r (mem_filter.mpr ⟨e,k⟩))
    exact ⟨l,mem_filter.mpr ⟨el,eq.symm,less⟩,lt⟩
  by_cases e : F.Nonempty
  · obtain ⟨l,el,u⟩ := exists_min_image F B e
    obtain ⟨a,b,c⟩ := mem_filter.mp el
    refine le_trans (card_le_card ?_) (cheap l a)
    intro j ej
    obtain ⟨k,i,t⟩ := step j ej
    obtain ⟨h,v⟩ := mem_filter.mp ej
    exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,(congrArg Prod.fst v).trans b.symm,
      (u k i).trans_lt t,lt_of_eq_of_lt (congrArg Prod.snd v) c⟩
  have : patch T y B A p = ∅ := eq_empty_of_forall_notMem fun j ej => by
    obtain ⟨l,el,_⟩ := step j ej
    exact e ⟨l,el⟩
  rw [this,card_empty]
  exact Nat.zero_le _

lemma trim_order (cheap : Price T y B A d) (inS : ∀ j ∈ T, y j ∈ S)
    (ta : ∀ j ∈ T, A j < m) (tb : ∀ j ∈ T, B j < m) :
    ∃ U ⊆ T, T.card ≤ U.card + S.card*m*d ∧
      (U.image fun j => (y j, B j, A j)).card ≤ 2*(S.card*m) := by
  let P := S ×ˢ range m
  have size : P.card = S.card*m := by rw [card_product,card_range]
  let U := clean T y B A
  have sub : U ⊆ T := filter_subset ..
  refine ⟨U,sub,?_,?_⟩
  · have w : T \ U ⊆ P.biUnion (patch T y B A) := by
      intro j e
      have a := (mem_sdiff.mp e).1
      exact mem_biUnion.mpr ⟨(y j,A j),mem_product.mpr ⟨inS j a,mem_range.mpr (ta j a)⟩,
        mem_filter.mpr ⟨e,rfl⟩⟩
    have h := (card_le_card w).trans (card_biUnion_le_card_mul P (patch T y B A) d
      (fun p _ => patch_cost cheap p))
    rw [size] at h
    have := card_sdiff_add_card_eq_card sub
    omega
  rw [two_mul,← size]
  refine History.chain_count _ _ _ ?_ ?_ ?_
  · rintro p b a e
    obtain ⟨j,i,eq⟩ := mem_image.mp e
    obtain ⟨rfl,u⟩ := Prod.mk.inj eq
    obtain ⟨rfl,_⟩ := Prod.mk.inj u
    exact mem_product.mpr ⟨inS _ (sub i),mem_range.mpr (tb _ (sub i))⟩
  · rintro p b a e
    obtain ⟨j,i,eq⟩ := mem_image.mp e
    obtain ⟨rfl,u⟩ := Prod.mk.inj eq
    obtain ⟨_,rfl⟩ := Prod.mk.inj u
    exact mem_product.mpr ⟨inS _ (sub i),mem_range.mpr (ta _ (sub i))⟩
  rintro p b a f g i j lt
  obtain ⟨l,e,eq⟩ := mem_image.mp i
  obtain ⟨k,h,eq'⟩ := mem_image.mp j
  obtain ⟨rfl,u⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
  obtain ⟨r,v⟩ := Prod.mk.inj eq'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
  exact le_of_not_gt fun t => (mem_filter.mp h).2 ⟨l,sub e,r,lt,t⟩

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.patch_cost
#print axioms OrchardRoots.Vista.trim_order
