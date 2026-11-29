import Mathlib

namespace OccupiedCells

/-- Count the same common second pivot for both remaining marks of each carrier. -/
theorem common_return_count {E U V : Type*} [DecidableEq V]
    (lines : Finset E) (first : Finset U) (second : Finset V)
    (C D : E → U → Finset V) (within : ∀ e ∈ lines, ∀ u ∈ first, C e u ⊆ second) :
    (∑ e ∈ lines, ∑ u ∈ first, (C e u ∩ D e u).card) =
      ∑ u ∈ first, ∑ v ∈ second, (lines.filter (fun e => v ∈ C e u ∧ v ∈ D e u)).card := by
  classical
  have hc (e) (he : e ∈ lines) (u) (hu : u ∈ first) :
      C e u ∩ D e u = second.filter (fun v => v ∈ C e u ∧ v ∈ D e u) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨within e he u hu h.1, h⟩, And.right⟩
  calc
    _ = ∑ e ∈ lines, ∑ u ∈ first, ∑ v ∈ second,
          if v ∈ C e u ∧ v ∈ D e u then 1 else (0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro u hu
      rw [hc e he u hu, Finset.card_filter]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp only [Finset.card_filter]

/-- An intersection count exceeding the budget for all ordered pairs
forces a single pivot pair supporting more than that many original lines. -/
theorem pin_common_returns {E U V : Type*} [DecidableEq V]
    (lines : Finset E) (first : Finset U) (second : Finset V)
    (C D : E → U → Finset V) (within : ∀ e ∈ lines, ∀ u ∈ first, C e u ⊆ second)
    (budget : ℕ) (many : first.card * (second.card * budget) <
      ∑ e ∈ lines, ∑ u ∈ first, (C e u ∩ D e u).card) :
    ∃ u ∈ first, ∃ v ∈ second, budget < (lines.filter
      (fun e => v ∈ C e u ∧ v ∈ D e u)).card := by
  classical
  rw [common_return_count lines first second C D within] at many
  by_contra! small
  apply (Nat.not_lt_of_ge ?_) many
  calc
    _ ≤ ∑ u ∈ first, ∑ _v ∈ second, budget :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => small u hu v hv
    _ = _ := by simp

end OccupiedCells
