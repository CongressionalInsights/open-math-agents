import TableTriangles

/-!
# A single large matching whose endpoints support a dense part of the original table
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open SimpleGraph SimpleGraph.TripartiteFromTriangles
open SimpleGraph.TripartiteFromTriangles.Graph

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [Fintype α] [Fintype β] [Fintype γ]
  {m C R D K : ℕ}

def Extraction (R C K : ℕ) : Prop :=
  ∀ (α β γ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [Fintype α] [Fintype β] [Fintype γ] (t : Finset (α × β × γ)) [ExplicitDisjoint t],
    ∀ m, 0 < m → pop α β γ ≤ R*m → m^2 ≤ C*t.card →
      ∃ c, m^2 ≤ K*(returns t c).card

theorem extraction (R C : ℕ) (rp : 0 < R) (cp : 0 < C) :
    ∃ K : ℕ, 0 < K ∧ Extraction R C K := by
  obtain ⟨D,dp,e⟩ := dense_triangles R C rp cp
  refine ⟨C^2*D*R,by positivity,?_⟩
  intro α β γ _ _ _ _ _ _ t _ m mp n h
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < t.card by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,mul_zero] at h
      exact (Nat.pow_pos mp).not_ge h)
  have ne : (univ : Finset γ).Nonempty := ⟨x.2.2,mem_univ _⟩
  obtain ⟨c,_,hi⟩ := exists_max_image _ (fun j => (returns t j).card) ne
  let N := pop α β γ
  have mm : m^2 ≤ C*N^2 := h.trans (Nat.mul_le_mul_left _ (first_two t))
  have mn : m ≤ C*N := by
    by_contra! no
    have a : C*N^2 ≤ (C*N)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) C)
    exact (Nat.pow_lt_pow_left no (by decide : (2:ℕ) ≠ 0)).not_ge (mm.trans a)
  have bound : ((graph t).cliqueFinset 3).card ≤ R*m*(returns t c).card := by
    refine (triangle_cover t).trans ((sum_le_sum hi).trans ?_)
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_trans (show Fintype.card γ ≤ N by unfold N pop;omega) n)
  refine ⟨c,Nat.le_of_mul_le_mul_right ?_ mp⟩
  calc
    m^2*m ≤ C*N^2*(C*N) := Nat.mul_le_mul mm mn
    _ = C^2*N^3 := by ring
    _ ≤ C^2*(D*((graph t).cliqueFinset 3).card) := Nat.mul_le_mul_left _ (e α β γ t m n h)
    _ ≤ C^2*(D*(R*m*(returns t c).card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
    _ = C^2*D*R*(returns t c).card*m := by ring

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.extraction
