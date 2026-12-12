import TableExtraction

/-!
# Keeping the original indices of the extracted matching and all the induced pairs
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open SimpleGraph.TripartiteFromTriangles
variable {I X Z J : Type} {A : Finset I} {m R C K : ℕ}
  {x : I → X} {z : I → Z} {w : I → J}

def Paired (A : Finset I) (x : I → X) (z : I → Z) :=
  ∀ i ∈ A, ∀ j ∈ A, x i = x j → z i = z j → i = j

variable [DecidableEq X] [DecidableEq Z] [DecidableEq J]

def code (A : Finset I) (x : I → X) (z : I → Z) (w : I → J)
    (i : A) : ↥(A.image x) × ↥(A.image z) × ↥(A.image w) :=
  (⟨x i,mem_image_of_mem _ i.property⟩,⟨z i,mem_image_of_mem _ i.property⟩,
    ⟨w i,mem_image_of_mem _ i.property⟩)

def codes (A : Finset I) (x : I → X) (z : I → Z) (w : I → J) :=
  univ.image (code A x z w)

lemma code_fields (i : A) (a : A.image x) (b : A.image z) (c : A.image w) :
    code A x z w i = (a,b,c) ↔ x i = ↑a ∧ z i = ↑b ∧ w i = ↑c := by
  simp only [code,Prod.mk.injEq,Subtype.ext_iff]

lemma mem_codes (a : A.image x) (b : A.image z) (c : A.image w) :
    (a,b,c) ∈ codes A x z w ↔ ∃ i ∈ A, x i = ↑a ∧ z i = ↑b ∧ w i = ↑c := by
  constructor
  · intro e
    obtain ⟨i,_,s⟩ := mem_image.mp e
    exact ⟨i,i.property,(code_fields ..).mp s⟩
  rintro ⟨i,hi,s⟩
  exact mem_image.mpr ⟨⟨i,hi⟩,mem_univ _,(code_fields ..).mpr s⟩

lemma codes_disjoint (a : Paired A x z) (b : Paired A x w) (c : Paired A z w) :
    ExplicitDisjoint (codes A x z w) where
  inj₀ := by
    intro i j k i' h e
    obtain ⟨l,hl,u,v,r⟩ := (mem_codes ..).mp h
    obtain ⟨p,hp,u',v',r'⟩ := (mem_codes ..).mp e
    obtain rfl := c _ hl _ hp (v.trans v'.symm) (r.trans r'.symm)
    exact Subtype.ext (u.symm.trans u')
  inj₁ := by
    intro i j k j' h e
    obtain ⟨l,hl,u,v,r⟩ := (mem_codes ..).mp h
    obtain ⟨p,hp,u',v',r'⟩ := (mem_codes ..).mp e
    obtain rfl := b _ hl _ hp (u.trans u'.symm) (r.trans r'.symm)
    exact Subtype.ext (v.symm.trans v')
  inj₂ := by
    intro i j k k' h e
    obtain ⟨l,hl,u,v,r⟩ := (mem_codes ..).mp h
    obtain ⟨p,hp,u',v',r'⟩ := (mem_codes ..).mp e
    obtain rfl := a _ hl _ hp (u.trans u'.symm) (v.trans v'.symm)
    exact Subtype.ext (r.symm.trans r')

lemma codes_card (a : Paired A x z) (w : I → J) : (codes A x z w).card = A.card := by
  have inj : Function.Injective (code A x z w) := by
    intro i j eq
    apply Subtype.ext
    exact a _ i.property _ j.property
      (congrArg (fun t => t.1.val) eq) (congrArg (fun t => t.2.1.val) eq)
  rw [codes,card_image_of_injective _ inj,card_univ,Fintype.card_coe]

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.codes_disjoint
#print axioms OrchardRoots.Window.codes_card
