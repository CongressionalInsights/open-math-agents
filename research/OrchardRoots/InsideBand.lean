import CrossingTimes

/-!
# Codes and labels inside one strip of ranks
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


def Fits (f : Wires α) (A : Finset α) (i m : ℕ) (s : ℝ) (p : α) :=
  (above f A s p).card < i ∧ i ≤ (above f A s p).card + m

lemma Fits.same (v : Fits f A i m s p) (e : f.value p s = f.value q s) :
    Fits f A i m s q := by
  unfold Fits above at *
  rwa [←e]

lemma Fits.inside (e : Fits f A i m s p) (a : p ∈ A) :
    p ∈ front f A i s \ front f A (i-m) s := by
  obtain ⟨b,d⟩ := e
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,b⟩,fun l => by have := (mem_filter.mp l).2;omega⟩

lemma Fits.close (c : Cap f A 4) (v : Fits f A i m s p) :
    dist (above f A s p) (front f A i s) ≤ m+4 := by
  obtain ⟨lo,hi⟩ := v
  have sub : above f A s p ⊆ front f A i s := by
    intro q e
    obtain ⟨j,w⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨j,(higher_lt w j).trans lo⟩
  have l : above f A s p ∆ front f A i s ⊆ front f A i s \ above f A s p := by
    intro q e
    rcases mem_symmDiff.mp e with ⟨a,b⟩|⟨a,b⟩
    · exact (b (sub a)).elim
    exact mem_sdiff.mpr ⟨a,b⟩
  refine (card_le_card l).trans ?_
  have a := card_sdiff_add_card_eq_card sub
  have b := front_upper c i s
  omega

lemma tick_fits (e : p ∈ tick f A i m s) : Fits f A i (m+4) s p := by
  rcases mem_union.mp e with g|g <;> obtain ⟨_,h,l,_⟩ := mem_filter.mp g <;>
    exact ⟨by omega,by omega⟩

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.Fits.inside
#print axioms OrchardRoots.Band.Fits.close
#print axioms OrchardRoots.Band.tick_fits
