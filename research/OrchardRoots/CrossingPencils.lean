import AxisCurve
import DenseRows

/-!
# Cover straight axes by a bounded number of pencils or a base line
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {F : Curve}

def centered (p : P) : Pencil := ⟨p,1⟩

def along (v : P) : Pencil := ⟨v,0⟩

def Pencil.holds (g : Pencil) (b : Axis) :=
  g.carries b ∧ g.atPt b.base ≠ 0

lemma holds_center (h : b.through p) (e : p ≠ b.base) :
    (centered p).holds b := by
  refine ⟨?_,?_⟩
  · obtain ⟨t,rfl⟩ := h
    simp only [Pencil.carries,centered,Pencil.atPt,one_smul,add_sub_cancel_left,wedge,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  simpa only [centered,Pencil.atPt,one_smul,sub_ne_zero] using e

lemma holds_along (v : a.good) (e : wedge a.dir b.dir = 0) :
    (along a.dir).holds b := by
  simpa [Pencil.holds,Pencil.carries,along,Pencil.atPt] using And.intro e v.1

lemma meet_point (e : wedge a.dir b.dir ≠ 0) : ∃ p, a.through p ∧ b.through p := by
  obtain ⟨u,v,f⟩ := two_vectors e (b.base-a.base)
  refine ⟨a.base + u • a.dir,⟨u,rfl⟩,-v,?_⟩
  rw [neg_smul]
  exact sub_eq_iff_eq_add.mp (show a.base + u • a.dir - -(v • b.dir) = b.base by
    rw [sub_neg_eq_add,add_assoc,←f,add_sub_cancel])

def caseOf (b : Axis) (g : Option Pencil) (a : Axis) := match g with
  | none => value b.eqn a.base = 0
  | some h => h.holds a

theorem cover_crossings (cross : Crossings F z s) (good : ∀ i ∈ s, (z i).good)
    (pick : ∃ j ∈ s, value F (z j).base ≠ 0) :
    ∃ b : Axis, b.good ∧ ∃ G : Finset (Option Pencil), G.card ≤ F.totalDegree+3 ∧
      ∀ i ∈ s, ∃ g ∈ G, caseOf b g (z i) := by
  obtain ⟨j,hj,off⟩ := pick
  let b := z j
  have ok : b.good := good j hj
  obtain ⟨T,u,f⟩ := Axis.finite_on ok off
  let G := insert none (insert (some (along b.dir))
    ((insert b.base T).image fun p => some (centered p)))
  refine ⟨b,ok,G,?_,?_⟩
  · apply (card_insert_le ..).trans
    apply (Nat.add_le_add_right (card_insert_le ..) _).trans
    have d := (card_image_le (f := fun p => some (centered p)) (s := insert b.base T)).trans
      (card_insert_le ..)
    omega
  intro i hi
  by_cases hit : b.through (z i).base
  · exact ⟨none,mem_insert_self ..,b.eqn_value hit⟩
  by_cases e : wedge b.dir (z i).dir = 0
  · exact ⟨some (along b.dir),mem_insert_of_mem (mem_insert_self ..),holds_along ok e⟩
  obtain ⟨p,pb,pi⟩ := meet_point e
  have ne : p ≠ (z i).base := fun eq => hit (eq ▸ pb)
  have pt : p ∈ insert b.base T := by
    rw [mem_insert]
    exact or_iff_not_imp_left.mpr fun k => f _ pb (cross j hj i hi e p pb pi k ne)
  exact ⟨some (centered p),mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem (fun r => some (centered r)) pt)),holds_center pi ne⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.cover_crossings
