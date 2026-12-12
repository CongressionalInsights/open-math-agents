import SeedGain

/-!
# Boundedly many extra anchors suffice in boundedly many intersection rounds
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

lemma next_seed (sub : ∀ l ∈ T, l ∈ four S) (busy : Busy S T C) (big : 2*C ≤ S.card)
    (ps : p ∈ S) (late : p ∉ stages S T q A (i+1)) :
    S.card + 2*C*score S T q (stages S T q A i) ≤
      2*C*score S T q (stages S T q (insert p A) (i+1)) := by
  apply seed_gain sub busy big (p := p) _ _ ps late
  · exact seed _ (mem_union_left _ (mem_insert_self ..))
  · exact Subset.trans subset_union_right (seed _)
  · exact stages_mono (subset_insert ..) S T q (i+1)

/-- No assumption about the line cap outside the indicated four-point
lines is needed. The generators are independent of the placement. -/
theorem few_seeds (sub : ∀ l ∈ T, l ∈ four S) (piv : History.Marked S T q)
    (busy : Busy S T C) (cp : 0 < C) (big : 2*C ≤ S.card) :
    ∃ A ⊆ S, A.card ≤ 6*C ∧ stages S T q A (6*C+1) = S := by
  by_contra! no
  have grow : ∀ i : ℕ, i ≤ 6*C+1 → ∃ A ⊆ S, A.card ≤ i ∧
      i*S.card ≤ 2*C*score S T q (stages S T q A i) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨∅,empty_subset _,by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨A,as,sa,t⟩ := ih (by omega)
      have e : ¬S ⊆ stages S T q A (i+1) :=
        fun all => no A as (by omega)
          (Subset.antisymm (stages_in piv as _) (Subset.trans all (stages_increase S T q A hi)))
      obtain ⟨p,ps,late⟩ := not_subset.mp e
      refine ⟨insert p A,insert_subset ps as,(card_insert_le ..).trans (by omega),?_⟩
      rw [Nat.succ_mul,add_comm]
      exact (Nat.add_le_add_left t _).trans (next_seed sub busy big ps late)
  obtain ⟨A,_,_,many⟩ := grow _ le_rfl
  have t := many.trans (Nat.mul_le_mul_left _ (score_le ..))
  rw [show 2*C*(3*S.card) = 6*C*S.card by ring,add_mul,one_mul] at t
  omega

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.few_seeds
