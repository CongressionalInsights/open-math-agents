import InsideBand
import WalkBound
import PrevCost

/-!
# All events in a block use few labels and differ in few signs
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


def slot (f : Wires α) (A : Finset α) (i m : ℕ) (s : ℝ) := bin (times f A i m) m s

lemma variation_slot (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (es : slot f A i m s = l) (et : slot f A i m t = l)
    (h : j = i ∨ j = i-m) :
    front f A j s ∆ front f A j t ⊆ swept f A i m (interval (times f A i m) m l) := by
  refine variation u c _ _ ?_ h
  let L := times f A i m
  intro w ew a b
  have o : Monotone (bin L m) := fun _ _ h => Nat.div_le_div_right (epoch_monotone L h)
  change bin L m s = l at es
  change bin L m t = l at et
  refine mem_filter.mpr ⟨ew,le_antisymm ((o b).trans ?_) (le_trans ?_ (o a))⟩
  · rcases max_choice s t with e|e
    · rw [e,es]
    rw [e,et]
  rcases min_choice s t with e|e
  · rw [e,es]
  rw [e,et]

def Held (f : Wires α) (A : Finset α) (i m l : ℕ) (p : α) :=
  ∃ s, Fits f A i m s p ∧ slot f A i m s = l

def belt (f : Wires α) (A : Finset α) (i m l : ℕ) := A.filter (Held f A i m l)

lemma belt_size (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (mp : 0 < m) (i l : ℕ) : (belt f A i m l).card ≤ 21*m := by
  let L := interval (times f A i m) m l
  let Z := swept f A i m L
  have n : Z.card ≤ m*16 :=
    (swept_size c _ _ _).trans (Nat.mul_le_mul_right _ (interval_size _ mp l))
  rcases (belt f A i m l).eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨p,ep⟩ := e
  obtain ⟨_,s,_,es⟩ := mem_filter.mp ep
  have sub : belt f A i m l ⊆ (front f A i s \ front f A (i-m) s) ∪ Z := by
    intro q e
    obtain ⟨j,t,a,er⟩ := mem_filter.mp e
    obtain ⟨b,h⟩ := mem_sdiff.mp (a.inside j)
    by_cases d : q ∈ Z
    · exact mem_union_right _ d
    have w {j : ℕ} := variation_slot (j := j) u c er es
    refine mem_union_left _ (mem_sdiff.mpr ⟨?_,?_⟩)
    · exact Classical.byContradiction fun g =>
        d (w (Or.inl rfl) (mem_symmDiff.mpr (Or.inl ⟨b,g⟩)))
    exact fun g => d (w (Or.inr rfl) (mem_symmDiff.mpr (Or.inr ⟨g,h⟩)))
  refine (card_le_card sub).trans ((card_union_le ..).trans ?_)
  have := between_size c i m s
  omega

lemma diameter (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (mp : 0 < m) (fs : Fits f A i m s p) (ft : Fits f A i m t q)
    (es : slot f A i m s = l) (et : slot f A i m t = l) :
    dist (above f A s p) (above f A t q) ≤ 26*m := by
  have v : dist (front f A i s) (front f A i t) ≤ m*16 :=
    (card_le_card (variation_slot u c es et (Or.inl rfl))).trans
      ((swept_size c ..).trans (Nat.mul_le_mul_right _ (interval_size _ mp l)))
  refine (triangle _ (front f A i s) _).trans
    ((Nat.add_le_add (fs.close c) ((triangle _ (front f A i t) _).trans
      (Nat.add_le_add v ((Belt.flip ..).le.trans (ft.close c))))).trans ?_)
  omega

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.belt_size
#print axioms OrchardRoots.Band.diameter
