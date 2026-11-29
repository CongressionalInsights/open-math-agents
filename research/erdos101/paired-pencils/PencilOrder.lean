import Std

namespace Erdos101PencilOrder
open Lean.Grind Std

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def project (p x : K) : K := (x-p)⁻¹

private theorem inv_sub_inv (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹-b⁻¹ = (b-a)*a⁻¹*b⁻¹ := by
  have h₁ := Field.mul_inv_cancel ha
  have h₂ := Field.mul_inv_cancel hb
  grind

private theorem same_side (a b : K) (hab : a < b)
    (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) : b⁻¹ < a⁻¹ := by
  have hd : 0 < b-a := by grind
  have hprod : 0 < a⁻¹*b⁻¹ := by
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact OrderedRing.mul_pos
        (Field.IsOrdered.inv_pos_iff.mpr ha) (Field.IsOrdered.inv_pos_iff.mpr hb)
    · exact OrderedRing.mul_pos_of_neg_of_neg
        (Field.IsOrdered.inv_neg_iff.mpr ha) (Field.IsOrdered.inv_neg_iff.mpr hb)
  have ha : a ≠ 0 := by grind
  have hb : b ≠ 0 := by grind
  have hx := OrderedRing.mul_pos hd hprod
  apply OrderedAdd.sub_pos_iff.mp
  rw [inv_sub_inv a b ha hb]
  grind

theorem before (a b c p : K) (hab : a < b) (hbc : b < c) (hp : p < a) :
    project p c < project p b ∧ project p b < project p a := by
  unfold project
  constructor <;> apply same_side <;> grind

theorem after (a b c p : K) (hab : a < b) (hbc : b < c) (hp : c < p) :
    project p c < project p b ∧ project p b < project p a := by
  unfold project
  constructor <;> apply same_side <;> grind

theorem between_first_second (a b c p : K) (ha : a < p) (hb : p < b) (hc : b < c) :
    project p a < project p c ∧ project p c < project p b := by
  unfold project
  constructor
  · have h₁ := Field.IsOrdered.inv_neg_iff.mpr (show a-p < 0 by grind)
    have h₂ := Field.IsOrdered.inv_pos_iff.mpr (show 0 < c-p by grind)
    grind
  · apply same_side <;> grind

theorem between_second_third (a b c p : K) (ha : a < b) (hb : b < p) (hc : p < c) :
    project p b < project p a ∧ project p a < project p c := by
  unfold project
  constructor
  · apply same_side <;> grind
  · have h₁ := Field.IsOrdered.inv_neg_iff.mpr (show a-p < 0 by grind)
    have h₂ := Field.IsOrdered.inv_pos_iff.mpr (show 0 < c-p by grind)
    grind

end Erdos101PencilOrder
