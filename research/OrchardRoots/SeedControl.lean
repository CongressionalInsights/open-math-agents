import FewSeeds

/-!
# Placements that agree on the anchors agree everywhere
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
variable {A B D : Finset ℝ²} {i j : ℕ}

lemma agree_next (sub : ∀ l ∈ T, l ∈ four S) (piv : History.Marked S T q)
    (h : Placement S T q g L) (k : Placement S T q g' L') (s : A ⊆ S)
    (same : ∀ t ∈ A, g t = g' t) :
    ∀ t ∈ rise S T q A, g t = g' t := by
  intro t ht
  rcases mem_union.mp ht with m|m
  · exact same _ m
  obtain ⟨ts,large⟩ := mem_filter.mp m
  by_contra ne
  have b := h.one_collision k sub ts ne
  have cover : rays T q A t ⊆ (star T t).filter (fun l => L l = L' l) := by
    intro l hl
    obtain ⟨m,x,xa,xl,d⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨m,h.same_line k piv (mem_filter.mp m).1 (s xa) xl d (same _ xa)⟩
  have low := (card_le_card cover).trans b
  omega

lemma agree_stages (sub : ∀ l ∈ T, l ∈ four S) (piv : History.Marked S T q)
    (h : Placement S T q g L) (k : Placement S T q g' L') (s : A ⊆ S)
    (same : ∀ t ∈ A, g t = g' t) (j : ℕ) :
    ∀ t ∈ stages S T q A j, g t = g' t := by
  induction j with
  | zero =>
    intro t ht
    rcases mem_union.mp ht with m|m
    · exact same _ m
    obtain ⟨l,hl,rfl⟩ := mem_image.mp m
    exact (h.fix _ hl).trans (k.fix _ hl).symm
  | succ j ih => exact agree_next sub piv h k (stages_in piv s j) ih

theorem seed_control (sub : ∀ l ∈ T, l ∈ four S) (piv : History.Marked S T q)
    (busy : Busy S T C) (cp : 0 < C) (big : 2*C ≤ S.card) :
    ∃ A ⊆ S, A.card ≤ 6*C ∧ ∀ {g g' : ℝ² → ℝ²} {L L' : Sweep.Line → Sweep.Line},
      Placement S T q g L → Placement S T q g' L' →
      (∀ p ∈ A, g p = g' p) → ∀ p ∈ S, g p = g' p := by
  obtain ⟨A,s,m,e⟩ := few_seeds sub piv busy cp big
  refine ⟨A,s,m,?_⟩
  intro g g' L L' h k agree
  have r := agree_stages sub piv h k s agree (6*C+1)
  rwa [e] at r

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.seed_control
