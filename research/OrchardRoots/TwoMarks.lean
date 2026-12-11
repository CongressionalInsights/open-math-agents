import FewSecants

/-! The last passage to the supremum is adapted from the R1 reduction. -/
namespace OrchardRoots.Secants
open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1 Asymptotics Filter
open scoped Classical Finset

/-- Enough to capture two points apiece, with the same polynomial on
all the surviving lines. The degree and density can depend on δ. -/
def TwoMarks : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    δ * (S.card : ℝ)^2 ≤ (four_lines_finite S).toFinset.card →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
    ∃ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ)^2 ≤ B.card ∧
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧ (∀ L ∈ B, hits S P L)

theorem erdos_of_two_marks (capture : TwoMarks) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨D,η,hη,N,hget⟩ := capture ε hε
  obtain ⟨M,hfew⟩ := few_secants D η hη
  have hbound (S : Finset ℝ²) (hn : max N M ≤ S.card)
      (hcap : NonCollinearFor 5 (S : Set ℝ²)) :
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ)^2 := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
    by_contra! large
    obtain ⟨P,hP,hd,B,hB,hfour,hpair⟩ := hget S ((le_max_left ..).trans hn) hcap large.le
    exact (not_lt_of_ge hB) (hfew S ((le_max_right ..).trans hn) hcap P hP hd B hfour hpair)
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ)^2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    have h := hbound T (hTcard ▸ hn) (he ▸ hS)
    simpa only [he, hTcard] using h
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

#print axioms erdos_of_two_marks
end OrchardRoots.Secants
