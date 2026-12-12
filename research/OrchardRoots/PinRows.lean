import PinGeometry

/-!
# One equation for each incidence of an original line and one of its marks
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S B : Finset ℝ²} {T U : Finset Line} {m C d : ℕ} {L : Line}

abbrev Row (B : Finset ℝ²) (U : Finset Line) :=
  {e : B × U // (e.1 : ℝ²) ∈ (e.2 : Line)}

def anchor (r : Row B U) : B := r.val.1
def carrier (r : Row B U) : Line := r.val.2

lemma row_mem (r : Row B U) : carrier r ∈ U := r.val.2.property
lemma incident (r : Row B U) : (anchor r : ℝ²) ∈ carrier r := r.property

lemma row_ext {r t : Row B U} (p : anchor r = anchor t)
    (l : carrier r = carrier t) : r = t :=
  Subtype.ext (Prod.ext p (Subtype.ext l))

lemma mem_owned {P R : Type} [Fintype R] {f : R → P} {p : P} {r : R} :
    r ∈ owned f p ↔ f r = p := by simp [owned]

lemma anchor_many (p : B) :
    (U.filter fun l => (p : ℝ²) ∈ l).card ≤
      (owned (anchor (B := B) (U := U)) p).card := by
  apply card_le_card_of_surjOn carrier
  intro l hl
  obtain ⟨a,b⟩ := mem_filter.mp hl
  exact ⟨⟨(p,⟨l,a⟩),b⟩, mem_owned.mpr rfl,rfl⟩

structure Pairs (B : Finset ℝ²) (U : Finset Line) where
  q : Row B U → B
  s : Row B U → B
  ql : ∀ r, (q r : ℝ²) ∈ carrier r
  sl : ∀ r, (s r : ℝ²) ∈ carrier r
  pq : ∀ r, anchor r ≠ q r
  ps : ∀ r, anchor r ≠ s r
  qs : ∀ r, q r ≠ s r

lemma exists_pairs (h : ∀ l ∈ U, l ∈ four B) : Nonempty (Pairs B U) := by
  have one (r : Row B U) : ∃ q s : B, (q : ℝ²) ∈ carrier r ∧ (s : ℝ²) ∈ carrier r ∧
      anchor r ≠ q ∧ anchor r ≠ s ∧ q ≠ s := by
    let W := B.filter fun p => p ∈ carrier r
    have e : W.card = 4 := four_points (h _ (row_mem r))
    have w : (anchor r : ℝ²) ∈ W := mem_filter.mpr ⟨(anchor r).property,incident r⟩
    have size : 1 < (W.erase (anchor r : ℝ²)).card := by rw [card_erase_of_mem w,e];decide
    obtain ⟨q,hq,s,hs,diff⟩ := one_lt_card.mp size
    obtain ⟨pq,cq⟩ := mem_erase.mp hq
    obtain ⟨ps,cs⟩ := mem_erase.mp hs
    obtain ⟨mq,lq⟩ := mem_filter.mp cq
    obtain ⟨ms,ls⟩ := mem_filter.mp cs
    exact ⟨⟨q,mq⟩,⟨s,ms⟩,lq,ls,fun u => pq (congrArg Subtype.val u.symm),
      fun u => ps (congrArg Subtype.val u.symm),fun u => diff (congrArg Subtype.val u)⟩
  choose q s ok using one
  exact ⟨q,s,fun r => (ok r).1,fun r => (ok r).2.1,fun r => (ok r).2.2.1,
    fun r => (ok r).2.2.2.1,fun r => (ok r).2.2.2.2⟩

variable (g : Pairs B U)

def Pairs.coeff (p : B) (r : Row B U) : Vector2 :=
  (if p = anchor r then normal (g.q r) (g.s r) else 0) +
  (if p = g.q r then normal (g.s r) (anchor r) else 0) +
  (if p = g.s r then normal (anchor r) (g.q r) else 0)

lemma Pairs.zero_off (r : Row B U) (p : B) (hp : (p : ℝ²) ∉ carrier r) :
    g.coeff p r = 0 := by
  have h (q : B) (m : (q : ℝ²) ∈ carrier r) : p ≠ q := fun e => hp (e ▸ m)
  simp [Pairs.coeff,h _ (incident r),h _ (g.ql r),h _ (g.sl r)]

lemma Pairs.own (r : Row B U) : g.coeff (anchor r) r = normal (g.q r) (g.s r) := by
  simp [Pairs.coeff,g.pq r,g.ps r]

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.exists_pairs
