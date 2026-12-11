import Positions

/-! An order criterion for the fixed positions lemma.
The intervals are indexed by blocks and by the pivot in whose pencil
they were measured. The orders at distinct pivots need not agree. -/
namespace OrchardRoots
open Finset
open scoped Classical

theorem interval_count {A B Y H : Type*} [LinearOrder H]
    (left : Finset A) (right : Finset B)
    (yl : A → Y) (yr : B → Y) (lo hi : A → H) (low high : B → H) (h : ℕ)
    (lDepth : ∀ b ∈ right,
      (left.filter (fun a => yl a = yr b ∧ lo a ≤ low b ∧ low b ≤ hi a)).card ≤ h)
    (rDepth : ∀ a ∈ left,
      (right.filter (fun b => yl a = yr b ∧ low b ≤ lo a ∧ lo a ≤ high b)).card ≤ h)
    (cells : Finset (A × B)) (hc : ∀ e ∈ cells, e.1 ∈ left ∧ e.2 ∈ right ∧
      yl e.1 = yr e.2 ∧ lo e.1 ≤ high e.2 ∧ low e.2 ≤ hi e.1) :
    cells.card ≤ (left.card + right.card) * h := by
  let I (a : A) := right.filter (fun b => yl a = yr b ∧ low b ≤ lo a ∧ lo a ≤ high b)
  let J (b : B) := left.filter (fun a => yl a = yr b ∧ lo a ≤ low b ∧ low b ≤ hi a)
  let P (a : A) := (I a).image (fun b => (a,b))
  let Q (b : B) := (J b).image (fun a => (a,b))
  have sub : cells ⊆ left.biUnion P ∪ right.biUnion Q := by
    rintro ⟨a,b⟩ he
    obtain ⟨ha,hb,hy,h₁,h₂⟩ := hc (a,b) he
    rcases le_total (low b) (lo a) with hba | hab
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr
        ⟨b,mem_filter.mpr ⟨hb,hy,hba,h₁⟩,rfl⟩⟩
    · apply mem_union_right
      exact mem_biUnion.mpr ⟨b,hb,mem_image.mpr
        ⟨a,mem_filter.mpr ⟨ha,hy,hab,h₂⟩,rfl⟩⟩
  calc
    _ ≤ (left.biUnion P).card + (right.biUnion Q).card :=
      (card_le_card sub).trans (card_union_le ..)
    _ ≤ (∑ a ∈ left, (P a).card) + ∑ b ∈ right, (Q b).card :=
      Nat.add_le_add card_biUnion_le card_biUnion_le
    _ ≤ (∑ _ ∈ left, h) + ∑ _ ∈ right, h := by
      exact Nat.add_le_add (sum_le_sum fun a ha => card_image_le.trans (rDepth a ha))
        (sum_le_sum fun b hb => card_image_le.trans (lDepth b hb))
    _ = _ := by simp [add_mul]

/-- The bound on overlaps forces repetitions of actual original IDs,
with globally common slot indices. The two keys in a cell encode
their pivot and the respective subinterval and block. -/
theorem positions_of_intervals {A B Y H I P : Type*} [LinearOrder H]
    [DecidableEq A] [DecidableEq B] [DecidableEq P]
    (left : Finset A) (right : Finset B)
    (yl : A → Y) (yr : B → Y) (lo hi : A → H) (low high : B → H) (h : ℕ)
    (lDepth : ∀ b ∈ right,
      (left.filter (fun a => yl a = yr b ∧ lo a ≤ low b ∧ low b ≤ hi a)).card ≤ h)
    (rDepth : ∀ a ∈ left,
      (right.filter (fun b => yl a = yr b ∧ low b ≤ lo a ∧ lo a ≤ high b)).card ≤ h)
    (ids : Finset I) (key : I → A × B) (pos : I → P) (slots : Finset P)
    (hc : ∀ i ∈ ids, (key i).1 ∈ left ∧ (key i).2 ∈ right ∧
      yl (key i).1 = yr (key i).2 ∧ lo (key i).1 ≤ high (key i).2 ∧ low (key i).2 ≤ hi (key i).1)
    (hs : ∀ i ∈ ids, pos i ∈ slots)
    (hu : ∀ i ∈ ids, ∀ j ∈ ids, key i = key j → pos i = pos j → i = j)
    (m b : ℕ)
    (size : (left.card + right.card) * h * m + 2^slots.card * b * slots.card < ids.card) :
    ∃ cells ⊆ ids.image key, b < cells.card ∧ ∃ pattern ⊆ slots, m < pattern.card ∧
      ∀ c ∈ cells, ∀ p ∈ pattern, ∃! i, i ∈ ids ∧ key i = c ∧ pos i = p := by
  have bound := interval_count left right yl yr lo hi low high h lDepth rDepth
    (ids.image key) (by
      intro e he
      obtain ⟨i,hi',rfl⟩ := mem_image.mp he
      exact hc i hi')
  apply common_positions ids key pos slots hs hu m b
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right m bound) _) size

#print axioms interval_count
#print axioms positions_of_intervals
end OrchardRoots
