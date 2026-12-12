import LevelSets

/-!
# A change of level has a witness at a tied height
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


def others (f : Wires α) (A : Finset α) (s : ℝ) (p : α) :=
  (A.erase p).filter fun q => f.value p s ≤ f.value q s

def boundary (f : Wires α) (A : Finset α) (i : ℕ) (s : ℝ) :=
  A.filter fun p => (above f A s p).card < i ∧ i ≤ (above f A s p).card+4 ∧
    ∃ q ∈ A, p ≠ q ∧ f.value p s = f.value q s

lemma boundary_size (c : Cap f A 4) (i : ℕ) (s : ℝ) :
    (boundary f A i s).card ≤ 8 := by
  refine (card_le_card ?_).trans (between_size c i 4 s)
  intro p e
  obtain ⟨j,a,b,_⟩ := mem_filter.mp e
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨j,a⟩,fun l => by have := (mem_filter.mp l).2; omega⟩

lemma above_others : above f A t p ⊆ others f A t p := by
  intro q e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ b,a⟩,b.le⟩

lemma meets_boundary (c : Cap f A 4) (a : p ∈ A)
    (l : (above f A t p).card < i) (r : i ≤ (others f A t p).card) :
    p ∈ boundary f A i t := by
  refine mem_filter.mpr ⟨a,l,?_,?_⟩
  · have sub : others f A t p ⊆ above f A t p ∪ A.filter fun q => f.value q t = f.value p t := by
      intro q e
      obtain ⟨s,w⟩ := mem_filter.mp e
      have j := (mem_erase.mp s).2
      rcases w.eq_or_lt with b|b
      · exact mem_union_right _ (mem_filter.mpr ⟨j,b.symm⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨j,b⟩)
    exact r.trans ((card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add le_rfl (c _ _))))
  obtain ⟨q,e⟩ := sdiff_nonempty.mpr
    (fun z : others f A t p ⊆ above f A t p => l.not_ge (r.trans (card_le_card z)))
  obtain ⟨m,n⟩ := mem_sdiff.mp e
  obtain ⟨s,w⟩ := mem_filter.mp m
  obtain ⟨ne,j⟩ := mem_erase.mp s
  exact ⟨q,j,ne.symm,w.eq_or_lt.resolve_right fun b => n (mem_filter.mpr ⟨j,b⟩)⟩

lemma open_above (f : Wires α) (A : Finset α) (p : α) (i : ℕ) :
    IsOpen {s | i ≤ (above f A s p).card} := by
  refine isOpen_iff_forall_mem_open.mpr fun s e => ?_
  let U := fun q => {t | f.value p t < f.value q t}
  have u (q) : IsOpen (U q) := isOpen_lt (by unfold value; fun_prop) (by unfold value; fun_prop)
  refine ⟨⋂ q ∈ above f A s p, U q,?_,isOpen_biInter_finset (fun q _ => u q),
    Set.mem_iInter₂.mpr (fun _ a => (mem_filter.mp a).2)⟩
  intro t h
  exact (show i ≤ _ from e).trans (card_le_card fun q b =>
    mem_filter.mpr ⟨(mem_filter.mp b).1,Set.mem_iInter₂.mp h q b⟩)

lemma open_others (f : Wires α) (A : Finset α) (p : α) (i : ℕ) :
    IsOpen {s | (others f A s p).card < i} := by
  refine isOpen_iff_forall_mem_open.mpr fun s e => ?_
  let U := fun q => {t | f.value q t < f.value p t}
  have u (q) : IsOpen (U q) := isOpen_lt (by unfold value; fun_prop) (by unfold value; fun_prop)
  let X := A.erase p \ others f A s p
  refine ⟨⋂ q ∈ X, U q,?_,isOpen_biInter_finset (fun q _ => u q),?_⟩
  · intro t h
    refine lt_of_le_of_lt (card_le_card (show others f A t p ⊆ others f A s p from ?_)) e
    intro q b
    obtain ⟨j,w⟩ := mem_filter.mp b
    exact Classical.byContradiction fun n =>
      w.not_gt (Set.mem_iInter₂.mp h q (mem_sdiff.mpr ⟨j,n⟩))
  refine Set.mem_iInter₂.mpr fun q a => ?_
  obtain ⟨j,n⟩ := mem_sdiff.mp a
  exact lt_of_not_ge fun w => n (mem_filter.mpr ⟨j,w⟩)

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.boundary_size
#print axioms OrchardRoots.Band.open_above
#print axioms OrchardRoots.Band.open_others
