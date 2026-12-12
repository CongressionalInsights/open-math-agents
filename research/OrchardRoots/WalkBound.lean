import CrossingTimes
import ClockBins

/-!
# Bounding the variation of both boundary sets by a single clock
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


def swept (f : Wires α) (A : Finset α) (i m : ℕ) (I : Finset ℝ) :=
  I.biUnion (tick f A i m)

lemma swept_size (c : Cap f A 4) (i m : ℕ) (I : Finset ℝ) :
    (swept f A i m I).card ≤ I.card*16 :=
  card_biUnion_le_card_mul _ _ _ fun _ _ => tick_size c ..

lemma variation (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (s t : ℝ) (e : ∀ x ∈ times f A i m, min s t ≤ x → x ≤ max s t → x ∈ I)
    (h : j = i ∨ j = i-m) :
    front f A j s ∆ front f A j t ⊆ swept f A i m I := by
  intro p hp
  have hit : ∃ x ∈ Set.Icc (min s t) (max s t), p ∈ boundary f A j x := by
    rcases le_total s t with z|z
    · rw [min_eq_left z,max_eq_right z]
      exact somewhere c z hp
    rw [min_eq_right z,max_eq_left z]
    rw [symmDiff_comm] at hp
    exact somewhere c z hp
  obtain ⟨x,⟨l,r⟩,b⟩ := hit
  have v : p ∈ tick f A i m x := by
    rcases h with rfl|rfl
    · exact mem_union_left _ b
    exact mem_union_right _ b
  exact mem_biUnion.mpr ⟨x,e x (time_of u v) l r,v⟩

lemma displacement (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (e : epoch (times f A i m) t ≤ epoch (times f A i m) s)
    (b : epoch (times f A i m) s ≤ epoch (times f A i m) t + k) :
    dist (front f A i s) (front f A i t) ≤ (k+1)*16 := by
  let L := times f A i m
  let a := min s t
  let b' := max s t
  let B := L.filter fun x => a ≤ x ∧ x ≤ b'
  have l : a ≤ b' := min_le_max
  have n : B.card ≤ k+1 := by
    refine ((cut_interval L a b').resolve_right l.not_gt).trans ?_
    unfold a b' L
    rcases le_total s t with h|h
    · rw [min_eq_left h,max_eq_right h];omega
    rw [min_eq_right h,max_eq_left h];omega
  have ch := variation (i := i) (m := m) (I := B) u c s t
    (fun x h l r => mem_filter.mpr ⟨h,l,r⟩) (Or.inl rfl)
  exact (card_le_card ch).trans ((swept_size c i m B).trans (Nat.mul_le_mul_right _ n))

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.variation
#print axioms OrchardRoots.Band.displacement
