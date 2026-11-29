import OMAReductions.R_Green69_green_69_R1_H2_R1
import Mathlib.Algebra.MvPolynomial.CommRing

-- Credit: @CongressionalInsights

/-! A nonzero equation on a pair of plane points, of degree at most d in
each endpoint separately. Specializing one endpoint exposes all exceptional
fibers with a single nonzero coefficient polynomial. -/
namespace MatchingCore
open Finset MvPolynomial Green69
open scoped Classical

abbrev Point := ℝ × ℝ
abbrev Form := MvPolynomial (Fin 2) ℝ
abbrev Equation := MvPolynomial (Fin 2) Form
noncomputable def value (F : Form) (p : Point) := eval ![p.1,p.2] F
noncomputable def slice (H : Equation) (p : Point) : Form := map (eval ![p.1,p.2]) H
noncomputable def hits (A : Finset Point) (F : Form) := A.filter fun p => value F p = 0

theorem endpoint_budget (d : ℕ) (A B : Finset Point) (E : Finset (Point × Point))
    (ends : E ⊆ A ×ˢ B) (H : Equation) (hn : H ≠ 0) (dy : H.totalDegree ≤ d)
    (dx : ∀ m ∈ H.support, (H.coeff m).totalDegree ≤ d)
    (zero : ∀ e ∈ E, value (slice H e.1) e.2 = 0) :
    ∃ F G : Form, F ≠ 0 ∧ G ≠ 0 ∧ F.totalDegree ≤ d ∧ G.totalDegree ≤ d ∧
      E.card ≤ (hits A F).card*B.card + A.card*(hits B G).card := by
  classical
  obtain ⟨m,hm⟩ := (MvPolynomial.support_nonempty.mpr hn)
  let F := H.coeff m
  have reg (p : Point) (hp : value F p ≠ 0) : slice H p ≠ 0 := by
    intro h
    apply hp
    simpa [slice,F,value,coeff_map] using congrArg (coeff m) h
  let row (p : Point) : Form := if value F p = 0 then 1 else slice H p
  let cand := insert 1 (A.image row)
  obtain ⟨G,hG,largest⟩ := exists_max_image cand (fun f => (hits B f).card) (insert_nonempty ..)
  have valid (p : Point) : row p ≠ 0 ∧ (row p).totalDegree ≤ d := by
    by_cases h : value F p = 0
    · simp [row,h]
    · exact ⟨by simpa only [row,if_neg h] using reg p h,
        by simpa only [row,if_neg h] using (show (slice H p).totalDegree ≤ H.totalDegree from Finset.sup_mono (MvPolynomial.support_map_subset ..)).trans dy⟩
  have vg : G ≠ 0 ∧ G.totalDegree ≤ d := by
    rcases mem_insert.mp hG with rfl | h
    · simp
    · obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact valid p
  have cover : E ⊆ hits A F ×ˢ B ∪ A.biUnion (fun p => {p} ×ˢ hits B (row p)) := by
    intro e he
    obtain ⟨a,b⟩ := mem_product.mp (ends he)
    by_cases h : value F e.1 = 0
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨a,h⟩,b⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e.1,a,
        mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨b,by simpa [row,h] using zero e he⟩⟩⟩)
  have rows : (A.biUnion fun p => {p} ×ˢ hits B (row p)).card ≤ A.card*(hits B G).card := by
    calc
      _ ≤ ∑ p ∈ A, ({p} ×ˢ hits B (row p)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ A, (hits B G).card := sum_le_sum (fun p hp => by
        simpa using largest (row p) (mem_insert_of_mem (mem_image_of_mem row hp)))
      _ = _ := by simp
  refine ⟨F,G,mem_support_iff.mp hm,vg.1,dx m hm,vg.2,?_⟩
  exact (card_le_card cover).trans ((card_union_le ..).trans (by rw [card_product]; omega))

theorem role_capture (A B P : Finset Point) (dis : Disjoint A B) (sub : A ∪ B ⊆ P)
    (pos : P.Nonempty) (E : Finset (Point × Point)) (ends : E ⊆ A ×ˢ B)
    (β : ℝ) (dense : β*(P.card : ℝ)^2 ≤ E.card) (H : Equation) (hn : H ≠ 0)
    (dy : H.totalDegree ≤ 3) (dx : ∀ m ∈ H.support, (H.coeff m).totalDegree ≤ 3)
    (zero : ∀ e ∈ E, value (slice H e.1) e.2 = 0) :
    ∃ S : Finset Point, (S ⊆ A ∨ S ⊆ B) ∧ β*P.card ≤ S.card ∧ OnCubic S := by
  obtain ⟨F,G,hF,hG,df,dg,sz⟩ := endpoint_budget 3 A B E ends H hn dy dx zero
  have sum : A.card + B.card ≤ P.card := (card_union_of_disjoint dis) ▸ card_le_card sub
  have ph : 0 < (P.card : ℝ) := by exact_mod_cast pos.card_pos
  have force (m : ℕ) (a : (hits A F).card ≤ m) (b : (hits B G).card ≤ m) : β*P.card ≤ m := by
    have h : E.card ≤ P.card*m := calc
      _ ≤ _ := sz
      _ ≤ m*B.card + A.card*m := Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_left _ b)
      _ = (A.card+B.card)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ sum
    apply (mul_le_mul_iff_left₀ ph).mp
    have bound : (E.card : ℝ) ≤ P.card*(m : ℝ) := by exact_mod_cast h
    linarith only [dense,bound]
  rcases le_total (hits A F).card (hits B G).card with h | h
  · exact ⟨hits B G,Or.inr (filter_subset ..),force _ h le_rfl,G,hG,dg,fun _ p => (mem_filter.mp p).2⟩
  · exact ⟨hits A F,Or.inl (filter_subset ..),force _ le_rfl h,F,hF,df,fun _ p => (mem_filter.mp p).2⟩

end MatchingCore

theorem OMA.solution : OMA.R_Green69_green_69_R1_H2_R1.H3 := by
  intro A B P E β dis sub hp ends dense H h
  exact MatchingCore.role_capture A B P dis sub hp E ends β dense H h.1 h.2.1 h.2.2.1 h.2.2.2
