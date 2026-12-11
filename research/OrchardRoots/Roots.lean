import RootTransfer
import ExternalSecants
import AllFour

/-! Results about the two original statements. All uses of the open declarations
are through `type_of%`, which reads a statement without using its proof. -/

namespace OrchardRoots
open EuclideanGeometry Finset MvPolynomial
open scoped Classical

theorem erdos_of_unmarked (h : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1) :
    type_of% @Erdos101.erdos_101 :=
  OMA.R_Erdos101_erdos_101_R1.main
    (OMA.R_Erdos101_erdos_101_R1_H1_R1.main h OMA.ExternalSecantsSolution)
    OMA.AllFourSolution

theorem erdos_of_weak_four (h : BoundedCapture 4) : type_of% @Erdos101.erdos_101 :=
  erdos_of_unmarked (extraction h)

theorem green_implies_erdos :
    (type_of% @Green69.green_69) → (type_of% @Erdos101.erdos_101) :=
  fun h => erdos_of_weak_four (from_green h 4)

/-- Failure of Erdős gives arbitrarily large examples escaping all curves up
to any prescribed degree. The very same four-point lines retain at least
three points each in the escaping subset. -/
theorem obstruction (bad : ¬ (type_of% @Erdos101.erdos_101)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∀ N : ℕ,
    ∃ S U : Finset ℝ², N ≤ S.card ∧ U ⊆ S ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
    ∃ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card : ℝ)^2 ≤ A.card ∧
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ 3 ≤ (U.filter (fun p => p ∈ L)).card) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) < c*S.card := by
  have h := mt erdos_of_unmarked bad
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 at h
  push Not at h
  exact h

#print axioms erdos_of_weak_four
#print axioms green_implies_erdos
#print axioms obstruction
end OrchardRoots
