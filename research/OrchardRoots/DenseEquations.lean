import TupleEquation
import SweepLadder

/-!
# The same polynomial on arbitrarily many scales and at least half the original lines
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S B : Finset ℝ²} {T U : Finset Line} {m C d : ℕ} {L : Line}

open MvPolynomial

def Shared (C : ℕ) (L : Line) (S : Finset ℝ²) (T : Finset Line) (G : Finset ℕ)
    {J : Type} [Fintype J] (F : MvPolynomial J ℚ) :=
  ∃ (B : ℕ → Finset ℝ²) (U : ℕ → Finset Line),
    (∀ i ∈ G, Core S T C i L (B i) (U i) ∧
      ∀ l : J → B i, ∀ c : J → Bool, aeval (choice (points (B i)) l c) F = 0) ∧
    ∀ i ∈ G, ∀ j ∈ G, i < j → B i ∩ B j = S.filter (fun p => p ∈ L) ∧ U i ∩ U j = {L}

theorem common_equation (C d j : ℕ) (cp : 0 < C) (dp : 2*(560*C) ≤ d) (jp : 0 < j)
    (J : Type) [Fintype J] (many : 624*(560*C) < Fintype.card J) :
    ∃ F : MvPolynomial J ℚ, F ≠ 0 ∧
      ∀ {S : Finset ℝ²} {T : Finset Line}, NonCollinearFor 5 (S : Set ℝ²) →
      (∀ l ∈ T, l ∈ four S) → S.card^2 ≤ C*T.card → scale (280*C) d (2*j) ≤ S.card →
      ∃ V ⊆ T, T.card ≤ 2*V.card ∧ ∀ L ∈ V, ∃ G : Finset ℕ, j ≤ G.card ∧
        (∀ m ∈ G, d ≤ m ∧ m ≤ scale (280*C) d (2*j)) ∧ Shared (560*C) L S T G F := by
  have pos : 0 < d := by omega
  obtain ⟨F,nz,h⟩ := core_equation J (scale (280*C) d (2*j)) (560*C) many
  refine ⟨F,nz,?_⟩
  intro S T cap sub mass big
  obtain ⟨V,v,half,g⟩ := attached cap sub cp mass d j pos jp big
  refine ⟨V,v,half,?_⟩
  intro L hl
  obtain ⟨G,k,e,B,U,b,s⟩ := g L hl
  refine ⟨G,k,e,B,U,fun m hm => ⟨b m hm,?_⟩,s⟩
  exact h (b m hm) (e m hm).2 (dp.trans (e m hm).1) (pos.trans_le (e m hm).1)

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.common_equation
