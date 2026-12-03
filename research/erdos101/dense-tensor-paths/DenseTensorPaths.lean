import Mathlib

namespace DenseTensorPaths

open Finset

/-- Count pairs of true paths at a common middle mark, allowing their end choices to agree. -/
theorem shared_middle_energy {P : Type*} (marks : Finset P) (d : P → ℕ) (records : ℕ)
    (h : records ≤ ∑ p ∈ marks, d p) :
    records^2 ≤ marks.card * ∑ p ∈ marks, (d p)^2 := by
  calc
    records^2 ≤ (∑ p ∈ marks, d p)^2 := Nat.pow_le_pow_left h _
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- The off-diagonal second moment in a cell counts common designated neighbors exactly. -/
theorem cell_codegree_identity {P Q : Type*} [DecidableEq P]
    (points : Finset P) (labels : Finset Q) (edge : Q → P → Prop)
    [∀ q p, Decidable (edge q p)] :
    ∑ q ∈ labels, ((points.bipartiteAbove edge q).offDiag).card =
    ∑ p ∈ points.offDiag, (labels.filter (fun q => edge q p.1 ∧ edge q p.2)).card := by
  let both (q : Q) (p : P × P) := edge q p.1 ∧ edge q p.2
  have rows (q : Q) :
      (points.bipartiteAbove edge q).offDiag = points.offDiag.bipartiteAbove both q := by
    ext p
    simp [mem_offDiag, both, and_assoc, and_left_comm, and_comm]
  simp_rw [rows]
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both

/-- Pool the nonempty cell-label pairs before applying the quadratic bound. -/
theorem path_cell_budget {I : Type*} (active : Finset I) (d : I → ℕ) (M G X : ℕ)
    (hM : active.card ≤ M)
    (hX : ∑ i ∈ active, d i * (d i - 1) ≤ G + X) :
    (∑ i ∈ active, d i)^2 ≤ M * ((∑ i ∈ active, d i) + G + X) := by
  have expand (x : ℕ) : x^2 = x + x*(x-1) := by
    cases x with
    | zero => decide
    | succ x => simp [pow_two, Nat.mul_add, Nat.add_comm, Nat.mul_comm]
  calc
    _ ≤ active.card * ∑ i ∈ active, (d i)^2 := sq_sum_le_card_mul_sum_sq
    _ = active.card * ((∑ i ∈ active, d i) + ∑ i ∈ active, d i*(d i-1)) := by
      simp_rw [expand, Finset.sum_add_distrib]
    _ ≤ M * ((∑ i ∈ active, d i) + (G+X)) := Nat.mul_le_mul hM (Nat.add_le_add_left hX _)
    _ = _ := by rw [Nat.add_assoc]

/-- Summing the good-pair budget only costs the largest cell occupancy once. -/
theorem cell_pair_sum {I : Type*} (cells : Finset I) (size : I → ℕ) (U : ℕ)
    (h : ∀ i ∈ cells, size i ≤ U) :
    ∑ i ∈ cells, (size i)^2 ≤ U * ∑ i ∈ cells, size i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => by
    simpa [pow_two] using Nat.mul_le_mul_right (size i) (h i hi))

/-- A bound at every arbitrarily large fixed partition scale excludes positive density. -/
theorem fixed_scale_exclusion (ρ C : ℝ) (hρ : 0 < ρ)
    (h : ∀ D : ℕ, 1 ≤ D → ρ^2 * (D : ℝ) ≤ C) : False := by
  obtain ⟨D, hD⟩ := exists_nat_gt (max 1 (C/ρ^2))
  have hpos : 0 < ρ^2 := sq_pos_of_pos hρ
  have hlarge : C/ρ^2 < D := lt_of_le_of_lt (le_max_right _ _) hD
  have h₁ : (1 : ℝ) < D := lt_of_le_of_lt (le_max_left _ _) hD
  have h₂ : 1 < D := by exact_mod_cast h₁
  have key := (div_lt_iff₀ hpos).mp hlarge
  linarith [h D (Nat.le_of_lt h₂), mul_comm (D : ℝ) (ρ^2)]

/-- A scale-dependent error that vanishes at each fixed scale suffices for the exclusion. -/
theorem vanishing_error_exclusion (ρ C : ℝ) (hρ : 0 < ρ)
    (h : ∀ D : ℕ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ρ^2 * (D : ℝ) ≤ C + ε) : False := by
  apply fixed_scale_exclusion ρ C hρ
  intro D hD
  by_contra! hlarge
  have he := h D hD ((ρ^2 * (D : ℝ) - C)/2) (by linarith)
  linarith

/-- The quadratic ray map in split coordinates is its own projective inverse. -/
theorem standard_quadratic_square (A B u v z : ℝ) :
    (A*(-B*u*v)*(A*z*u), A*(-B*u*v)*(A*z*v), -B*(A*z*u)*(A*z*v)) =
    ((-A^2*B*u*v*z)*u, (-A^2*B*u*v*z)*v, (-A^2*B*u*v*z)*z) := by
  apply Prod.ext
  · change A*(-B*u*v)*(A*z*u) = (-A^2*B*u*v*z)*u
    ring
  · apply Prod.ext <;> dsimp <;> ring

/-- An exterior invariant curve of degree at least three must meet a remaining base at multiplicity two. -/
theorem invariant_base_multiplicity (d a b : ℕ) (hd : 3 ≤ d) (h : d ≤ a+b) :
    2 ≤ a ∨ 2 ≤ b := by omega

/-- A coordinate of the unique diagonal-net witness, factored into its endpoint factors. -/
theorem diagonal_witness_entry (a b c d : ℝ) :
    (a^2*c)*(b*d^2) - (b^2*d)*(a*c^2) = a*b*c*d*(a*d-b*c) := by ring

/-- Three sides of a noncollinear triangle can have independent diagonal witnesses. -/
theorem triangle_witness_determinant :
    (630 : ℤ)*(2310*(-330)-2574*(-180)) -
    (-42)*((-71610)*(-330)-2574*7590) +
    (-12)*((-71610)*(-180)-2310*7590) = 39334680 := by norm_num

end DenseTensorPaths
