import ZoneSize

/-!
# Moving a rank boundary across an affine arrangement
-/

namespace OrchardRoots.Band
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}

open Belt (region dist flip triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}


def above (f : Wires α) (A : Finset α) (s : ℝ) (p : α) := region f A s (f.value p s)

def front (f : Wires α) (A : Finset α) (i : ℕ) (s : ℝ) :=
  A.filter fun p => (above f A s p).card < i

lemma higher (e : f.value q t ≤ f.value p t) : above f A t p ⊆ above f A t q :=
  fun _ a => mem_filter.mpr ⟨(mem_filter.mp a).1,e.trans_lt (mem_filter.mp a).2⟩

lemma higher_lt (e : f.value q t < f.value p t) (a : p ∈ A) :
    (above f A t p).card < (above f A t q).card := by
  apply card_lt_card
  exact ⟨higher e.le,fun s => lt_irrefl _ (mem_filter.mp (s (mem_filter.mpr ⟨a,e⟩))).2⟩

lemma front_upper (c : Cap f A 4) (i : ℕ) (t : ℝ) : (front f A i t).card ≤ i+4 := by
  rcases (front f A i t).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨p,ep,low⟩ := exists_min_image _ (fun q => f.value q t) h
  have sub : front f A i t ⊆ above f A t p ∪ A.filter fun q => f.value q t = f.value p t := by
    intro q e
    have g := (mem_filter.mp e).1
    rcases (low q e).eq_or_lt with u|u
    · exact mem_union_right _ (mem_filter.mpr ⟨g,u.symm⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨g,u⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (mem_filter.mp ep).2.le (c _ _)))

lemma front_lower (f : Wires α) (A : Finset α) (i : ℕ) (t : ℝ) :
    i ≤ (front f A i t).card ∨ front f A i t = A := by
  let L := front f A i t
  by_cases e : L = A
  · exact Or.inr e
  left
  obtain ⟨p,ep,high⟩ := exists_max_image (A \ L) (fun q => f.value q t)
    (sdiff_nonempty.mpr fun z => e (Subset.antisymm (filter_subset ..) z))
  obtain ⟨m,n⟩ := mem_sdiff.mp ep
  have a : i ≤ (above f A t p).card := le_of_not_gt (fun b => n (mem_filter.mpr ⟨m,b⟩))
  apply le_trans a
  exact card_le_card fun q g => Classical.byContradiction fun j =>
    (mem_filter.mp g).2.not_ge (high q (mem_sdiff.mpr ⟨(mem_filter.mp g).1,j⟩))

lemma front_mono (l : i ≤ j) : front f A i t ⊆ front f A j t :=
  fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le l⟩

lemma between_size (c : Cap f A 4) (i m : ℕ) (t : ℝ) :
    (front f A i t \ front f A (i-m) t).card ≤ m+4 := by
  have a := front_upper c i t
  have b := card_sdiff_add_card_eq_card
    (front_mono (f := f) (A := A) (t := t) (Nat.sub_le i m))
  rcases front_lower f A (i-m) t with w|w
  · omega
  rw [w,sdiff_eq_empty_iff_subset.mpr (show front f A i t ⊆ A from filter_subset ..)]
  simp

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.front_upper
#print axioms OrchardRoots.Band.front_lower
#print axioms OrchardRoots.Band.between_size
