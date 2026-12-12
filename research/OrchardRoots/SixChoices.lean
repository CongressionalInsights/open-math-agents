import SevenFlags
import ListGrowth

/-!
# Six choices per point, simultaneously for all placements fixing the marked pivots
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

abbrev Options (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) :=
  {h : (ℝ² → ℝ²) × (Sweep.Line → Sweep.Line) // Placement S T q h.1 h.2}

def missed (R : ℝ² → Finset ℝ²) (g : ℝ² → ℝ²) (S : Finset ℝ²)
    (l : Sweep.Line) : Prop :=
  ∃ p ∈ S, p ∈ l ∧ g p ∉ R p

/-- One list per point, chosen before the placement. Apart from fewer
than n²/C original four-point lines for each placement, all four marks
on each line are placed within their respective lists. -/
theorem six_choices (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {q : Sweep.Line → ℝ²},
      N ≤ S.card → (∀ l ∈ T, l ∈ four S) → History.Marked S T q →
      ∃ R : ℝ² → Finset ℝ², (∀ p, (R p).card ≤ 6) ∧
        ∀ (g : ℝ² → ℝ²) (L : Sweep.Line → Sweep.Line), Placement S T q g L →
        C*(T.filter (missed R g S)).card < S.card^2 := by
  let K := 2*C*(2*C*(6+1)+1)^(6+1)
  obtain ⟨N,few⟩ := seven_flags K (by unfold K; positivity)
  refine ⟨N+1,?_⟩
  intro S T q big sub pivot
  let F := fun v : Options S T q => v.val.1
  have pos : 0 < S.card := by omega
  obtain ⟨R,size,works⟩ := uniform_lists 6 C (S.card^2) Prod.snd F (flags_small sub)
    (by positivity) (fun w => (few (f := fun j => F (w j)) (w := fun j => (w j).val.2)
      (by omega) sub pivot (fun j => (w j).property)).le)
  refine ⟨R,size,?_⟩
  intro g L h
  apply lt_of_le_of_lt _ (works ⟨(g,L),h⟩)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_surjOn Prod.fst
  intro l hl
  obtain ⟨m,p,ps,pl,no⟩ := mem_filter.mp hl
  refine ⟨(l,p),?_,rfl⟩
  simp only [mem_coe,mem_filter,mem_flags]
  exact ⟨⟨⟨m,ps⟩,pl⟩,no⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.six_choices
