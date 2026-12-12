import TableIndices

/-!
# One class of original records with a dense family of cross pairs
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open SimpleGraph.TripartiteFromTriangles
variable {I X Z J : Type} {A : Finset I} {m R C K : ℕ}
  {x : I → X} {z : I → Z} {w : I → J}

variable [DecidableEq X] [DecidableEq Z] [DecidableEq J]

theorem Extraction.pull (ex : Extraction R C K)
    (a : Paired A x z) (b : Paired A x w) (c : Paired A z w)
    (mp : 0 < m) (small : (A.image x).card + (A.image z).card + (A.image w).card ≤ R*m)
    (many : m^2 ≤ C*A.card) :
    ∃ B ⊆ A, (∀ i ∈ B, ∀ j ∈ B, w i = w j) ∧
      ∃ D ⊆ A, m^2 ≤ K*D.card ∧ ∀ i ∈ D, x i ∈ B.image x ∧ z i ∈ B.image z := by
  let dis := codes_disjoint a b c
  have sz : pop ↥(A.image x) ↥(A.image z) ↥(A.image w) ≤ R*m := by
    simpa only [pop,Fintype.card_coe] using small
  obtain ⟨p,d⟩ := ex _ _ _ (codes A x z w) m mp sz (by rwa [codes_card a])
  let B := A.filter (fun i => w i = p.val)
  let D := A.filter (fun i => x i ∈ B.image x ∧ z i ∈ B.image z)
  refine ⟨B,filter_subset ..,fun _ e _ f => (mem_filter.mp e).2.trans (mem_filter.mp f).2.symm,
    D,filter_subset ..,d.trans (Nat.mul_le_mul_left _ ?_),fun _ e => (mem_filter.mp e).2⟩
  let F (i : D) : ↥(A.image x) × ↥(A.image z) × ↥(A.image w) :=
    code A x z w ⟨i,(mem_filter.mp i.property).1⟩
  have cover : returns (codes A x z w) p ⊆ univ.image F := by
    intro q hq
    obtain ⟨q1,q2,q3⟩ := q
    obtain ⟨u,⟨b',v⟩,⟨a',r⟩⟩ := mem_filter.mp hq
    obtain ⟨i,hi,s,t,eq⟩ := (mem_codes ..).mp u
    obtain ⟨j,hj,s',_,e⟩ := (mem_codes ..).mp v
    obtain ⟨k,hk,_,t',f⟩ := (mem_codes ..).mp r
    refine mem_image.mpr ⟨⟨i,mem_filter.mpr ⟨hi,?_,?_⟩⟩,mem_univ _,
      (code_fields ..).mpr ⟨s,t,eq⟩⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,e⟩,s'.trans s.symm⟩
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,f⟩,t'.trans t.symm⟩
  exact (card_le_card cover).trans (card_image_le.trans_eq (by rw [card_univ,Fintype.card_coe]))

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.Extraction.pull
