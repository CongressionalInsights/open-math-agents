import SmallSupport

/-!
# Algebraic transitions force a positive density of cubes
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial LatinTable
open scoped Classical
noncomputable section


variable {L : Latin} {A : Finset P} {n k C D d R : ℕ}

lemma witness_mass (b : L.B.card ≤ n) (np : 0 < n) (W : Finset (Rows P))
    (mass : n^3 ≤ D * ∑ w ∈ largePairs L n D, (sources L w).card)
    (pairs : (∑ w ∈ largePairs L n D, (sources L w).card^2) ≤
      d^2 * ∑ q ∈ W, (L.witnesses q).card) :
    n^4 ≤ (D*d)^2 * ∑ q ∈ W, (L.witnesses q).card := by
  have sz : (largePairs L n D).card ≤ n^2 :=
    (card_filter_le ..).trans (by rw [card_product,sq];exact Nat.mul_le_mul b b)
  apply le_of_mul_le_mul_left _ (pow_pos np 2)
  calc
    _ = (n^3)^2 := by ring
    _ ≤ (D * ∑ w ∈ largePairs L n D, (sources L w).card)^2 := Nat.pow_le_pow_left mass _
    _ = D^2 * (∑ w ∈ largePairs L n D, (sources L w).card)^2 := mul_pow ..
    _ ≤ D^2 * (n^2 * (d^2 * ∑ q ∈ W, (L.witnesses q).card)) :=
      Nat.mul_le_mul_left _ ((cs _ _).trans (Nat.mul_le_mul sz pairs))
    _ = _ := by ring

lemma cube_mass (np : 0 < n) {W : Finset (Rows P)} (sub : W ⊆ L.rows)
    (support : W.card ≤ R*n^3) (mass : n^4 ≤ D * ∑ q ∈ W, (L.witnesses q).card) :
    n^5 ≤ D^2 * R * L.cubes.card := by
  have pay : (∑ q ∈ W, (L.witnesses q).card^2) ≤ L.cubes.card := by
    rw [cubes_eq_sum]
    exact sum_le_sum_of_subset sub
  apply le_of_mul_le_mul_left _ (pow_pos np 3)
  calc
    _ = (n^4)^2 := by ring
    _ ≤ (D * ∑ q ∈ W, (L.witnesses q).card)^2 := Nat.pow_le_pow_left mass _
    _ = D^2 * (∑ q ∈ W, (L.witnesses q).card)^2 := mul_pow ..
    _ ≤ D^2 * ((R*n^3)*L.cubes.card) :=
      Nat.mul_le_mul_left _ ((cs _ _).trans (Nat.mul_le_mul support pay))
    _ = _ := by ring

/-- It suffices for each ordered pair of pivots to have one bounded-degree
equation for the pairs of abscissae joined through a common third point. -/
theorem linked_cubes (k d C : ℕ) :
    ∃ R N : ℕ, 0 < R ∧ ∀ {A : Finset P} {L : Latin} {n : ℕ},
      N ≤ n → A.card ≤ n → Capped A k → L.A ⊆ A → L.B.card ≤ n → L.C.card ≤ n →
      Linked L d → n^2 ≤ C * L.T.card → n^5 ≤ R * L.cubes.card := by
  let D := 2*C^2
  refine ⟨((D*d)^2)^2 * supportCost k d D + 1,blockSize d (D*d*k^2),Nat.succ_pos _,?_⟩
  intro A L n big an cap rows b c eqs mass
  have np : 0 < n := (Nat.succ_pos _).trans_le big
  obtain ⟨W,sub,size,pairs⟩ := small_support cap an rows eqs D big
  exact (cube_mass np sub size (witness_mass b np W (large_mass b c np mass) pairs)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.linked_cubes
