import Mathlib

/-!
# Packing disjoint angular intervals in ordered lists
-/

namespace OrchardRoots.Grouping
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {P : α → β} {R : α → ℕ} {A B U V : Finset α}
    {a b p q : α} {m d g C h f : ℕ}


def Close (P : α → β) (R : α → ℕ) (m : ℕ) (a b : α) :=
  P a = P b ∧ R a < R b + m ∧ R b < R a + m

def Unique (A : Finset α) (P : α → β) (R : α → ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, P a = P b → R a = R b → a = b

def Apart (P : α → β) (R : α → ℕ) (m : ℕ) (V : Finset α) :=
  ∀ a ∈ V, ∀ b ∈ V, Close P R m a b → a = b

lemma Close.flip (u : Close P R m a b) : Close P R m b a :=
  ⟨u.1.symm,u.2.2,u.2.1⟩

lemma Apart.extend (u : Apart P R m V)
    (free : ∀ b ∈ V, ¬ Close P R m a b) : Apart P R m (insert a V) := by
  intro p i q j e
  rcases mem_insert.mp i with rfl|h
  · rcases mem_insert.mp j with rfl|l
    · rfl
    exact (free q l e).elim
  rcases mem_insert.mp j with rfl|l
  · exact (free p h e.flip).elim
  exact u _ h _ l e

lemma nearby (i : Unique A P R) (sub : B ⊆ A) (m : ℕ) (a : α) :
    (B.filter fun p => Close P R m p a).card ≤ 2*m := by
  refine le_trans (b := (Ico (R a - m) (R a + m)).card) ?_ (by rw [Nat.card_Ico]; omega)
  apply card_le_card_of_injOn R
  · intro p j
    obtain ⟨_,_,l,k⟩ := mem_filter.mp j
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr k.le,l⟩
  intro p j q k e
  obtain ⟨lp,g,_⟩ := mem_filter.mp j
  obtain ⟨lq,h,_⟩ := mem_filter.mp k
  exact i p (sub lp) q (sub lq) (g.trans h.symm) e

lemma pack (i : Unique A P R) (sub : B ⊆ A) (m : ℕ) (pos : 0 < m) :
    ∃ V ⊆ B, Apart P R m V ∧ B.card ≤ V.card*(2*m) := by
  let F := B.powerset.filter (Apart P R m)
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨V,e,best⟩ := exists_max_image F card ne
  obtain ⟨l,h⟩ := mem_filter.mp e
  have v := mem_powerset.mp l
  let G := fun a => B.filter fun p => Close P R m p a
  refine ⟨V,v,h,le_trans (card_le_card ?_) (card_biUnion_le_card_mul V G _
    (fun a _ => nearby i sub m a))⟩
  intro p j
  by_contra n
  have no (q) (eq : q ∈ V) (k : Close P R m p q) :=
    n (mem_biUnion.mpr ⟨q,eq,mem_filter.mpr ⟨j,k⟩⟩)
  have b := best (insert p V) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset j v),h.extend no⟩)
  by_cases ep : p ∈ V
  · exact no _ ep ⟨rfl,Nat.lt_add_of_pos_right pos,Nat.lt_add_of_pos_right pos⟩
  rw [card_insert_of_notMem ep] at b
  omega

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.nearby
#print axioms OrchardRoots.Grouping.pack
