import OfficialBridge
import Sampling

/-! The fixed-cap-four, exact-three case suffices for the official Erdős
statement, conditional on the uniform geometric estimate for cubic covers. -/
namespace GreenIteration
open Green69 Finset
open scoped Classical

/-- Other lines in the sample can still have four points. -/
def ExactThreeFour : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ R : Finset Point, AtMostOnLine 4 R →
    δ * (R.card : ℝ)^2 ≤ ((R ×ˢ R).filter fun e => e.1 ≠ e.2 ∧
      (R.filter fun p => p ∈ line[ℝ,e.1,e.2]).card = 3).card →
    ∃ S ⊆ R, c * R.card ≤ S.card ∧ OnCubic S

theorem erdos_of_exact_three (extract : ExactThreeFour) (cover : CoverLoss) :
    type_of% @Erdos101.erdos_101 :=
  erdos_of_green_four (OMA.R_Green69_green_69_R1.at_cap OMA.solution 4 extract) cover

end GreenIteration
#print axioms OMA.solution
#print axioms OMA.R_Green69_green_69_R1.main
#print axioms GreenIteration.erdos_of_exact_three
