import ZoneWires

/-!
# A count for interval covers of pairs of labels
-/

namespace OrchardRoots.Depth
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Zone.Wires

variable {α β γ : Type} {A B : Finset α} {T U V : Finset β} {R : Finset γ}
  {f : Wires α} {g : Wires γ} {x y : β → α} {v h : β → ℝ}
  {p q : α} {i j : β} {a b c : γ} {k m n d D : ℕ} {w s t z : ℝ}
  {P : ℝ → ℝ → Prop}

def arc (A : Finset α) (u : α → ℝ) (p q : α) :=
  A.filter fun z => u p ≤ u z ∧ u z ≤ u q

lemma arc_short (A : Finset α) (u : α → ℝ) (p : α) (b : ℕ) :
    (A.filter fun q => u p ≤ u q ∧ (arc A u p q).card ≤ b).card ≤ b := by
  let B := A.filter fun q => u p ≤ u q ∧ (arc A u p q).card ≤ b
  rcases B.eq_empty_or_nonempty with e|e
  · change B.card ≤ b
    simp [e]
  obtain ⟨q,i,h⟩ := exists_max_image B u e
  have inc : B ⊆ arc A u p q := by
    intro r j
    obtain ⟨l,w,_⟩ := mem_filter.mp j
    exact mem_filter.mpr ⟨l,w,h _ j⟩
  exact (card_le_card inc).trans (mem_filter.mp i).2.2

def nearby (A : Finset α) (u : α → ℝ) (b : ℕ) :=
  A.biUnion fun p => (A.filter fun q => u p ≤ u q ∧ (arc A u p q).card ≤ b).image
    fun q => (p,q)

lemma arc_small (A : Finset α) (u : α → ℝ) (b : ℕ) :
    (nearby A u b).card ≤ A.card*b :=
  card_biUnion_le_card_mul _ _ _ (fun p _ => card_image_le.trans (arc_short A u p b))

def IntervalFamily (A : Finset α) (u : α → ℝ) (T : Finset β) (C : β → Finset α) :=
  ∀ i ∈ T, ∀ p ∈ C i, ∀ q ∈ C i, arc A u p q ⊆ C i

lemma charged {b : ℕ} {C : β → Finset α} {u : α → ℝ}
    (interval : IntervalFamily A u T C)
    (inside : ∀ i ∈ T, C i ⊆ A)
    (ex : ∀ i ∈ T, x i ∈ C i) (ey : ∀ i ∈ T, y i ∈ C i)
    (inj : Set.InjOn (fun i => (x i,y i)) ↑T)
    (each : ∀ p ∈ A, (T.filter fun i => p ∈ C i).card ≤ k) :
    b*T.card ≤ 2*A.card*b^2 + A.card*k := by
  let B := T.filter fun i => (C i).card ≤ b
  let F := nearby A u b
  have map : Set.MapsTo (fun i => (x i,y i)) ↑B ↑(F ∪ F.image Prod.swap) := by
    intro i e
    obtain ⟨a,j⟩ := mem_filter.mp (show i ∈ B from e)
    have hx := ex i a
    have hy := ey i a
    rcases le_total (u (x i)) (u (y i)) with l|l
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,inside i a hx,mem_image.mpr
        ⟨_,mem_filter.mpr ⟨inside i a hy,l,(card_le_card (interval i a _ hx _ hy)).trans j⟩,rfl⟩⟩)
    exact mem_union_right _ (mem_image.mpr ⟨(y i,x i),mem_biUnion.mpr
      ⟨_,inside i a hy,mem_image.mpr ⟨_,mem_filter.mpr
        ⟨inside i a hx,l,(card_le_card (interval i a _ hy _ hx)).trans j⟩,rfl⟩⟩,rfl⟩)
  have sm : B.card ≤ A.card*b + A.card*b := (card_le_card_of_injOn _ map
    (inj.mono (show ↑B ⊆ (↑T : Set β) from fun _ e => (mem_filter.mp e).1))).trans
      ((card_union_le ..).trans (Nat.add_le_add (arc_small ..) (card_image_le.trans (arc_small ..))))
  have rev : ∑ i ∈ T, (A.filter fun p => p ∈ C i).card =
      ∑ p ∈ A, (T.filter fun i => p ∈ C i).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i p => p ∈ C i)
  have all := sum_le_sum each
  rw [sum_const,smul_eq_mul,←rev] at all
  have c : (T \ B).card*b ≤ A.card*k := by
    rw [←smul_eq_mul,←sum_const]
    refine le_trans ?_ ((sum_le_sum_of_subset (show T \ B ⊆ T from sdiff_subset)).trans all)
    refine sum_le_sum fun i e => ?_
    obtain ⟨a,j⟩ := mem_sdiff.mp e
    have b' : b < (C i).card := lt_of_not_ge fun l => j (mem_filter.mpr ⟨a,l⟩)
    exact b'.le.trans (card_le_card fun p ep => mem_filter.mpr ⟨inside i a ep,ep⟩)
  calc
    b*T.card = B.card*b + (T \ B).card*b := by
      rw [←add_mul,Nat.add_comm B.card,card_sdiff_add_card_eq_card (filter_subset ..),mul_comm]
    _ ≤ (A.card*b + A.card*b)*b + A.card*k := Nat.add_le_add (Nat.mul_le_mul_right _ sm) c
    _ = _ := by ring

end
end OrchardRoots.Depth

#print axioms OrchardRoots.Depth.arc_short
#print axioms OrchardRoots.Depth.charged
