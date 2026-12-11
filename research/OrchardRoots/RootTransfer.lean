import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1
import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-!
# From a cubic on the original rich pairs to the unmarked extraction in Erdős 101

The two registered statements use different concrete models of the affine plane.
All point sets below use the original coordinates. No extra witnesses are added.
-/

namespace OrchardRoots
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
noncomputable section

def chart : ℝ² ≃ₗ[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)

theorem coordinates (p : ℝ²) : ![(chart p).1, (chart p).2] = (fun i => p i) := by
  funext i
  fin_cases i <;> rfl

theorem line_chart {x y z : ℝ²} (h : z ∈ line[ℝ, x, y]) :
    chart z ∈ line[ℝ, chart x, chart y] := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

theorem cap_chart {S U : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (sub : U ⊆ S) :
    Green69.AtMostOnLine 4 (U.image chart) := by
  intro T hT col
  by_contra! hsize
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (show 5 ≤ T.card from hsize)
  apply h (↑(B.image chart.symm))
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp (hT (hB hu))
    simpa using sub hv
  · exact finite_toSet _
  · rw [Set.ncard_coe_finset, card_image_of_injective _ chart.symm.injective, hb]
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨chart.symm p, chart.symm v, ?_⟩
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
  obtain ⟨r, hr⟩ := hv x (hB hx)
  exact ⟨r, by rw [hr]; simp [vadd_eq_add]⟩

def rich (T : Finset (ℝ × ℝ)) :=
  (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧
    ∃ z ∈ T, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2])

theorem rich_bound (T : Finset (ℝ × ℝ)) :
    Green69.numPairsWithThird T ≤ T.card ^ 2 := by
  change (rich T).card ≤ _
  simpa only [rich, card_product, sq] using (card_le_card (filter_subset
    (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 ≠ p.2 ∧
      ∃ z ∈ T, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]) (T ×ˢ T)))

/-- Every distinct ambient line with three surviving points supplies a different rich pair. -/
theorem retained_pairs (S U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (U.filter (fun x => x ∈ L)).card) :
    A.card ≤ Green69.numPairsWithThird (U.image chart) := by
  change A.card ≤ (rich (U.image chart)).card
  apply card_le_card_of_surjOn
    (fun t : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, chart.symm t.1, chart.symm t.2])
  intro L hL
  obtain ⟨f, g⟩ := hA L hL
  obtain ⟨p, hp, q, hq, z, hz, pq, pz, qz⟩ := two_lt_card.mp g
  obtain ⟨pu, pl⟩ := mem_filter.mp hp
  obtain ⟨qu, ql⟩ := mem_filter.mp hq
  obtain ⟨zu, zl⟩ := mem_filter.mp hz
  have eq := OMA.R_Erdos101_erdos_101_R1.line_through f pl ql pq
  refine ⟨(chart p, chart q), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_image_of_mem _ pu, mem_image_of_mem _ qu⟩, chart.injective.ne pq,
    chart z, mem_image_of_mem _ zu, chart.injective.ne pz.symm, chart.injective.ne qz.symm,
    line_chart (by rwa [eq])⟩, ?_⟩
  simpa only [LinearEquiv.symm_apply_apply] using eq

/-- Allow any fixed density-dependent degree and a large-size threshold in Green's question. -/
def BoundedCapture (k : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ A : Finset (ℝ × ℝ), N ≤ A.card → Green69.AtMostOnLine k A →
    δ * (A.card : ℝ) ^ 2 ≤ Green69.numPairsWithThird A →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * A.card ≤ (A.filter fun p => eval ![p.1,p.2] F = 0).card

theorem from_green (green : type_of% @Green69.green_69) (k : ℕ) : BoundedCapture k := by
  intro δ hd
  obtain ⟨c, hc, h⟩ := green k δ hd
  refine ⟨3, c, hc, 0, ?_⟩
  intro A _ cap dense
  obtain ⟨T, sub, mass, F, ne, deg, van⟩ := h A cap dense
  exact ⟨F, ne, deg, mass.trans (Nat.cast_le.mpr (card_le_card fun p hp =>
    mem_filter.mpr ⟨sub hp, van p hp⟩))⟩

theorem size_transfer {δ n m : ℝ} (_hd : 0 < δ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (le : m ≤ n) (dense : δ * n^2 ≤ m^2) : δ * n ≤ m := by
  rcases hn.eq_or_lt with h|h
  · simpa [← h] using hm
  apply le_of_mul_le_mul_right _ h
  nlinarith [mul_le_mul_of_nonneg_left le hm]

theorem extraction (h : BoundedCapture 4) : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 := by
  intro δ hd
  obtain ⟨d, c, hc, N, capture⟩ := h δ hd
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / δ)
  refine ⟨d, c * δ, by positivity, M, ?_⟩
  intro S U big sub cap A many lines
  let V := U.image chart
  have vc : V.card = U.card := card_image_of_injective _ chart.injective
  have le : (V.card : ℝ) ≤ S.card := by rw [vc]; exact_mod_cast card_le_card sub
  have pairs : δ * (S.card : ℝ)^2 ≤ Green69.numPairsWithThird V :=
    many.trans (Nat.cast_le.mpr (retained_pairs S U A lines))
  have mass : δ * (S.card : ℝ) ≤ V.card := by
    apply size_transfer hd (by positivity) (by positivity) le
    exact pairs.trans (by exact_mod_cast rich_bound V)
  have large : N ≤ V.card := by
    have hnm : (N : ℝ) ≤ M * δ := ((div_lt_iff₀ hd).mp hM).le
    have hms : (M : ℝ) ≤ S.card := by exact_mod_cast big
    exact_mod_cast (hnm.trans (by nlinarith : (M : ℝ) * δ ≤ V.card))
  have inside : δ * (V.card : ℝ)^2 ≤ Green69.numPairsWithThird V :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) hd.le).trans pairs
  obtain ⟨F, hf, deg, count⟩ := capture V large (cap_chart cap sub) inside
  refine ⟨F, hf, deg, ?_⟩
  have eq : V.filter (fun p => eval ![p.1,p.2] F = 0) =
      (U.filter (fun p => eval (fun i => p i) F = 0)).image chart := by
    unfold V
    rw [filter_image]
    simp_rw [coordinates]
  rw [eq, card_image_of_injective (U.filter _) chart.injective] at count
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left mass hc.le).trans count

end
end OrchardRoots
