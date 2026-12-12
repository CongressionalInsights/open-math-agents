import ZonePairs

/-!
# Rotating a strict separation up to the first tie
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


lemma stop_at_meeting (v : f.speed p ≠ f.speed q) (lt : f.value p s < f.value q s)
    (less : |r-s| ≤ |f.meet p q-s|) : f.value p r ≤ f.value q r := by
  by_contra! g
  have w := meet_value v
  rcases le_total (f.speed p) (f.speed q) with a|a
  · have e : f.meet p q < s := lt_of_not_ge fun b => lt.not_ge (before a w b)
    have l : r < f.meet p q := lt_of_not_ge fun b => g.not_ge (after a w.symm b)
    rw [abs_of_neg (sub_neg.mpr (l.trans e)), abs_of_neg (sub_neg.mpr e)] at less
    linarith
  have e : s < f.meet p q := lt_of_not_ge fun b => lt.not_ge (after a w b)
  have l : f.meet p q < r := lt_of_not_ge fun b => g.not_ge (before a w.symm b)
  rw [abs_of_pos (sub_pos.mpr (e.trans l)), abs_of_pos (sub_pos.mpr e)] at less
  linarith

def Cap (f : Wires α) (A : Finset α) (d : ℕ) :=
  ∀ s h, (A.filter fun a => f.value a s = h).card ≤ d

lemma Cap.subset (u : Cap f A d) (sub : B ⊆ A) : Cap f B d := fun s h =>
  le_trans (card_le_card (filter_subset_filter _ sub)) (u s h)

theorem supporting_pair (u : Set.InjOn f.speed ↑B) (c : Cap f B d)
    (non : (f.below B s w).Nonempty) (large : m < B.card)
    (shallow : (f.below B s w).card ≤ m) :
    ∃ p q, f.Small B (m+d) p q (f.meet p q) ∧
      f.below B s w ⊆ f.below B (f.meet p q) (f.value p (f.meet p q)) := by
  let H := f.below B s w
  let G := H ×ˢ (B \ H)
  have ne : G.Nonempty := non.product (sdiff_nonempty.mpr
    (fun z => (shallow.trans_lt large).not_ge (card_le_card z)))
  have facts (a b) (h : (a,b) ∈ G) :
      a ∈ B ∧ b ∈ B ∧ a ≠ b ∧ f.value a s < f.value b s := by
    obtain ⟨e,l⟩ := mem_product.mp h
    obtain ⟨j,k⟩ := mem_sdiff.mp l
    obtain ⟨i,lt⟩ := mem_filter.mp e
    exact ⟨i,j,fun r => k (r ▸ e),lt.trans_lt (lt_of_not_ge (fun v =>
      k (mem_filter.mpr ⟨j,v⟩)))⟩
  obtain ⟨⟨p,q⟩,e,best⟩ := exists_min_image G (fun a => |f.meet a.1 a.2-s|) ne
  obtain ⟨i,j,n,_⟩ := facts _ _ e
  obtain ⟨ip,jq⟩ := mem_product.mp e
  let r := f.meet p q
  have eq := meet_value (show f.speed p ≠ f.speed q from fun t => n (u i j t))
  have hold (a b) (a₁ : a ∈ H) (b₁ : b ∈ B \ H) : f.value a r ≤ f.value b r := by
    have t : (a,b) ∈ G := mem_product.mpr ⟨a₁,b₁⟩
    obtain ⟨i,j,n,lt⟩ := facts _ _ t
    exact stop_at_meeting (fun w => n (u i j w)) lt (best _ t)
  refine ⟨p,q,⟨i,j,n,eq,?_⟩,?_⟩
  · have sub : f.below B r (f.value p r) ⊆ H ∪ (B.filter fun a => f.value a r = f.value p r) := by
      intro a ha
      obtain ⟨a₁,a₂⟩ := mem_filter.mp ha
      apply mem_union.mpr
      by_cases inH : a ∈ H
      · exact Or.inl inH
      exact Or.inr (mem_filter.mpr ⟨a₁,a₂.antisymm (hold _ _ ip (mem_sdiff.mpr ⟨a₁,inH⟩))⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add shallow (c _ _)))
  intro a ha
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(hold _ _ ha jq).trans_eq eq.symm⟩

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.stop_at_meeting
#print axioms OrchardRoots.Zone.supporting_pair
