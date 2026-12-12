import SixChoices

/-!
# Comparing two placements on the same incident labels
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}
variable {g' : ℝ² → ℝ²} {L' : Sweep.Line → Sweep.Line} {p a b : ℝ²} {C : ℕ}

def star (T : Finset Sweep.Line) (p : ℝ²) := T.filter fun l => p ∈ l

def Busy (S : Finset ℝ²) (T : Finset Sweep.Line) (C : ℕ) :=
  ∀ p ∈ S, S.card ≤ C*(star T p).card

lemma third_point (h : l ∈ four S) (a b : ℝ²) :
    ∃ p ∈ S, p ∈ l ∧ p ≠ a ∧ p ≠ b := by
  by_contra! no
  have sub : (S.filter fun p => p ∈ l) ⊆ ({a,b} : Finset ℝ²) := by
    intro x hx
    obtain ⟨m,t⟩ := mem_filter.mp hx
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (no x m t)
  have low := (card_le_card sub).trans (card_insert_le a {b})
  rw [card_singleton,four_points h] at low
  omega

lemma Placement.same_line (h : Placement S T q g L) (k : Placement S T q g' L')
    (piv : History.Marked S T q) (hl : l ∈ T) (hp : p ∈ S) (on : p ∈ l)
    (diff : p ≠ q l) (eq : g p = g' p) : L l = L' l := by
  obtain ⟨m,t⟩ := piv l hl
  have e := line_through (h.rich _ hl) (h.map _ hl _ hp on)
    (h.map _ hl _ m t) (h.inj.ne hp m diff)
  rw [eq,h.fix _ hl,←k.fix _ hl] at e
  exact e.symm.trans (line_through (k.rich _ hl) (k.map _ hl _ hp on)
    (k.map _ hl _ m t) (k.inj.ne hp m diff))

lemma Placement.one_collision (h : Placement S T q g L) (k : Placement S T q g' L')
    (sub : ∀ l ∈ T, l ∈ four S) (hp : p ∈ S) (ne : g p ≠ g' p) :
    ((star T p).filter (fun l => L l = L' l)).card ≤ 1 := by
  have line : ∀ l ∈ (star T p).filter (fun l => L l = L' l),
      l ∈ T ∧ line[ℝ,g p,g' p] = L l := by
    intro e m
    obtain ⟨s,eq⟩ := mem_filter.mp m
    obtain ⟨et,on⟩ := mem_filter.mp s
    exact ⟨et,line_through (h.rich e et) (h.map _ et _ hp on)
      (eq.symm ▸ k.map _ et _ hp on) ne⟩
  apply card_le_one.mpr
  intro a ha b hb
  exact h.distinct sub (line _ ha).1 (line _ hb).1 ((line _ ha).2.symm.trans (line _ hb).2)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.Placement.same_line
#print axioms OrchardRoots.Track.Placement.one_collision
