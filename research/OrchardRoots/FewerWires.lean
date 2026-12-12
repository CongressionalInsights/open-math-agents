import NearTimes

/-!
# Restricting the sign tests can only shorten distances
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

open Belt (region dist triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}
variable {B₀ H : Finset ℕ}


lemma shrink {U V : Finset α} (e : U = B ∩ X) (h : V = B ∩ Y) :
    dist U V ≤ dist X Y := by
  subst U V
  apply card_le_card
  intro p i
  rcases mem_symmDiff.mp i with ⟨l,r⟩|⟨l,r⟩
  · obtain ⟨a,b⟩ := mem_inter.mp l
    exact mem_symmDiff.mpr (Or.inl ⟨b,fun c => r (mem_inter.mpr ⟨a,c⟩)⟩)
  obtain ⟨a,b⟩ := mem_inter.mp l
  exact mem_symmDiff.mpr (Or.inr ⟨b,fun c => r (mem_inter.mpr ⟨a,c⟩)⟩)

lemma shrink_above (f : Wires α) (h : B ⊆ A) (s : ℝ) (p : α) :
    above f B s p = B ∩ above f A s p := by
  ext x
  simp only [above,region,mem_inter,mem_filter]
  exact ⟨fun e => ⟨e.1,h e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩

lemma Near.reduce (n : Near f A d s p) (h : B ⊆ A) : Near f B d s p := by
  obtain ⟨r,w⟩ := n
  refine ⟨r,(shrink (shrink_above f h s p) ?_).trans w⟩
  ext x
  simp only [act,mem_inter,mem_filter]
  exact ⟨fun e => ⟨e.1,h e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.shrink
#print axioms OrchardRoots.Band.Near.reduce
