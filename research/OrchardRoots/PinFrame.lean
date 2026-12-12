import PinRows

/-!
# Four original marks give overlap at most four
-/

namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S B : Finset ℝ²} {T U : Finset Line} {m C d : ℕ} {L : Line}

variable (g : Pairs B U)

lemma four_incident (h : ∀ l ∈ U, l ∈ four B) (l : Line) :
    ((univ : Finset (Row B U)).filter fun r => carrier r = l).card ≤ 4 := by
  by_cases hl : l ∈ U
  · rw [←four_points (h _ hl)]
    refine card_le_card_of_injOn (fun r => (anchor r : ℝ²)) ?_ ?_
    · intro r hr
      exact mem_filter.mpr ⟨(anchor r).property,(mem_filter.mp hr).2 ▸ incident r⟩
    · intro r hr t ht e
      exact row_ext (Subtype.ext e) ((mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm)
  have e (r : Row B U) : carrier r ≠ l := fun b => hl (b ▸ row_mem r)
  simp [e]

lemma Pairs.four_overlap (h : ∀ l ∈ U, l ∈ four B) : Sparse g.coeff 4 := by
  intro p q ne
  let l := line[ℝ, (p : ℝ²), (q : ℝ²)]
  refine ⟨_,four_incident h l,fun r hr => ?_⟩
  by_cases hp : (p : ℝ²) ∈ carrier r
  · right
    apply g.zero_off
    intro hq
    exact hr (mem_filter.mpr ⟨mem_univ _,(line_through (h _ (row_mem r)) hp hq
      (fun e => ne (Subtype.ext e))).symm⟩)
  exact Or.inl (g.zero_off r p hp)

theorem Pairs.pin_frame (h : ∀ l ∈ U, l ∈ four B) (hd : 2 ≤ d)
    (deg : ∀ p ∈ B, d ≤ (U.filter fun l => p ∈ l).card) : Frame d anchor g.coeff := by
  refine ⟨hd,fun p => ⟨(deg p p.property).trans (anchor_many p),?_⟩⟩
  intro r hr t ht ne
  have er := mem_owned.mp hr
  have et := mem_owned.mp ht
  have lm : carrier r ≠ carrier t := fun e => ne (row_ext (er.trans et.symm) e)
  have lp : (p : ℝ²) ∈ carrier r := er ▸ incident r
  have kp : (p : ℝ²) ∈ carrier t := et ▸ incident t
  have n (i : Row B U) : (g.q i : ℝ²) ≠ (g.s i : ℝ²) := fun e => g.qs i (Subtype.ext e)
  have pq : (p : ℝ²) ≠ (g.q t : ℝ²) := fun e => g.pq t (et.trans (Subtype.ext e))
  rw [show g.coeff p r = _ from er ▸ g.own r,show g.coeff p t = _ from et ▸ g.own t]
  exact directions (h _ (row_mem r)) (h _ (row_mem t)) lm lp kp
    (g.ql r) (g.sl r) (g.ql t) (g.sl t) (n r) (n t) pq

theorem Pairs.pin_dimension (h : ∀ l ∈ U, l ∈ four B) (hd : 2 ≤ d)
    (deg : ∀ p ∈ B, d ≤ (U.filter fun l => p ∈ l).card) :
    d * finrank ℝ (flex g.coeff) ≤ 48 * B.card := by
  have e := dimension (g.pin_frame h hd deg) (g.four_overlap h)
  rw [Fintype.card_coe] at e
  exact e

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.Pairs.pin_dimension
