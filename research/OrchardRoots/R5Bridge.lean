import EnergyCapture
import Moments

/-!
# The low branch of Green R5 alone suffices for Erdős 101

The finite moment inequalities here use the proof of the R5 reduction
by @julianibarz, specialized to an input table and the low branch.
The two unconditional moment and coloring inputs are from @leandromusser.
-/

namespace OrchardRoots.Energy
open Finset Green69 OMA.R_Green69_green_69_R5
open scoped Classical

theorem low_table_of_r5 (hLow : OMA.R_Green69_green_69_R5.H4)
    (k : ℕ) (hk : 3 ≤ k) : LowCapture k := by
  intro γ hγ
  obtain ⟨η,hη,c,hc,NL,hNL⟩ := hLow k hk γ (γ^3/2) (γ^4/8) hγ (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 / γ ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (6 / γ ^ 3)
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (8 / γ ^ 4)
  refine ⟨η,hη,3,c,hc,NL + N₁ + N₂ + N₃ + 1,?_⟩
  rintro A ⟨A₁,A₂,A₃,T,hTsub,hU1,hU2,hU3⟩ hn
    ⟨hA,hA₁,hA₂,hA₃,hD12,hD13,hD23,hTcol⟩ hTdense small
  change γ * (A.card : ℝ)^2 ≤ T.card at hTdense
  have hnR : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hN1A : (N₁ : ℝ) ≤ A.card := Nat.cast_le.mpr (by omega)
  have hN2A : (N₂ : ℝ) ≤ A.card := Nat.cast_le.mpr (by omega)
  have hN3A : (N₃ : ℝ) ≤ A.card := Nat.cast_le.mpr (by omega)
  change ∀ t ∈ T, t.2.2 ∈ line[ℝ,t.1,t.2.1] at hTcol
  have hA1le : (A₁.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₁)
  have hA2le : (A₂.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₂)
  have hA3le : (A₃.card : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA₃)
  have hTle : (T.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have h1 : (T.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr (card_quasigroup_le_mul hTsub hU1)
      simpa only [Nat.cast_mul] using this
    calc
      (T.card : ℝ) ≤ (A₁.card : ℝ) * (A₂.card : ℝ) := h1
      _ ≤ (A.card : ℝ) * (A.card : ℝ) :=
        mul_le_mul hA1le hA2le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (A.card : ℝ) ^ 2 := (sq _).symm
  have hQ2le : (((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card : ℕ) : ℝ) ≤
      (A.card : ℝ) ^ 3 := by
    have h1 : (((((A₁ ×ˢ A₂) ×ˢ (A₁ ×ˢ A₂)).filter (fun p => p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
        ∃ c ∈ A₃, (p.1.1, p.1.2, c) ∈ T ∧ (p.2.1, p.2.2, c) ∈ T)).card : ℕ) : ℝ) ≤
        (A₁.card : ℝ) * ((A₂.card : ℝ) * (A₁.card : ℝ)) := by
      have := Nat.cast_le (α := ℝ).mpr (card_Q2_le_cube A₁ A₂ A₃ hU1 hU2)
      simpa only [Nat.cast_mul] using this
    have h12 : (A₂.card : ℝ) * (A₁.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) :=
      mul_le_mul hA2le hA1le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      _ ≤ (A₁.card : ℝ) * ((A₂.card : ℝ) * (A₁.card : ℝ)) := h1
      _ ≤ (A.card : ℝ) * ((A.card : ℝ) * (A.card : ℝ)) :=
        mul_le_mul hA1le h12 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      _ = (A.card : ℝ) ^ 3 := by rw [pow_three]
  obtain ⟨hQ2_nat, hQ3_nat, hW1_nat, hE_nat, hPoly⟩ :=
    OMA.MomentsSolution A₁ A₂ A₃ T hD12 hD13 hD23 hTsub hTcol hU1 hU2 hU3
  obtain ⟨hQ3_lb, hW1_lb⟩ := energy_thresholds hnR hγ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hA1le hA2le hA3le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hTdense hTle hQ2le
    (cast_sq_le_mul_add hQ2_nat)
    (cast_cube_le_sq_mul_add hQ3_nat)
    (cast_sq_le_sq_mul_add hW1_nat)
    (hN₁.trans hN1A) (hN₂.trans hN2A) (hN₃.trans hN3A)

  have result := hNL A A₁ A₂ A₃ T (by omega) hA hA₁ hA₂ hA₃ hD12 hD13 hD23 hTsub
    hTdense hTcol hU1 hU2 hU3 hQ3_lb hW1_lb
  refine dispatch_energy (η := η) (n := (A.card : ℝ)) hE_nat ?_ ?_
  · intro large
    apply False.elim
    apply small.not_ge
    unfold LatinTable.energy LatinTable.weight LatinTable.transitions LatinTable.link LatinTable.rows
    dsimp only
    convert large using 1 <;> congr! 25
  intro hLo hExp
  obtain ⟨B,ba,big,F,nf,df,v⟩ := result hLo hExp hPoly
  exact ⟨F,nf,df,big.trans (Nat.cast_le.mpr
    (card_le_card fun p hp => mem_filter.mpr ⟨ba hp,v p hp⟩))⟩

/-- There is no high-energy or aligned-join assumption in this implication. -/
theorem erdos_of_r5_low (h : OMA.R_Green69_green_69_R5.H4) :
    type_of% @Erdos101.erdos_101 :=
  erdos_of_low_table (low_table_of_r5 h 4 (by decide))

#print axioms erdos_of_r5_low
end OrchardRoots.Energy
