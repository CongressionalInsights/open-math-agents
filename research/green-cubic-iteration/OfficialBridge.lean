import Iteration

/-! Transfer Green's finite iteration to the exact Erdős 101 supremum.
The finite-line and supremum arguments adapt the project's Erdős 101 R1
by @ubuwaits. Green proposed the iteration in Problem 71. -/
namespace GreenIteration
open Green69 EuclideanGeometry Filter Asymptotics Finset
open scoped Classical EuclideanGeometry

noncomputable def coord : ℝ² ≃ₗ[ℝ] Point :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)

private theorem col_map {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (g : V ≃ₗ[ℝ] W) (U : Finset V)
    (h : Collinear ℝ (U : Set V)) : Collinear ℝ ((U.map g.toEmbedding : Finset W) : Set W) := by
  obtain ⟨b,v,hh⟩ := (collinear_iff_exists_forall_eq_smul_vadd ..).mp h
  apply (collinear_iff_exists_forall_eq_smul_vadd ..).mpr
  refine ⟨g b,g v,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  obtain ⟨t,ht⟩ := hh x hx
  exact ⟨t,by simpa [vadd_eq_add] using congrArg g ht⟩

private theorem cap_map (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    AtMostOnLine 4 (S.map coord.toEmbedding) := by
  intro U sub col
  by_contra! h
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq (show 5 ≤ U.card by omega)
  let V := T.map coord.symm.toEmbedding
  have inside : V ⊆ S := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (sub (hT hx))
    simpa using hy
  exact cap V inside V.finite_toSet (by rw [Set.ncard_coe_finset]; simpa [V] using sz)
    (col_map coord.symm T (col.subset hT))

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private theorem official_bound (green : GreenFour) (cover : CoverLoss) (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ δ*(S.card : ℝ)^2 := by
  classical
  obtain ⟨N,hN⟩ := sparse_blocks green cover δ hd
  refine ⟨N,?_⟩
  intro S large cap
  let P := S.map coord.toEmbedding
  let Ls := (four_lines_finite S).toFinset
  let block (L : AffineSubspace ℝ ℝ²) := (S.filter fun p => p ∈ L).map coord.toEmbedding
  have line_mem {L} (h : L ∈ Ls) : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (four_lines_finite S).mem_toFinset.mp h
  have props (L) (hL : L ∈ Ls) :
      block L ⊆ P ∧ (block L).card = 4 ∧ Collinear ℝ (block L : Set Point) := by
    refine ⟨map_subset_map.mpr (filter_subset ..),by simpa [block] using four_points (line_mem hL),?_⟩
    apply col_map
    obtain ⟨⟨p,_,q,_,_,rfl⟩,_⟩ := line_mem hL
    have h : Collinear ℝ (line[ℝ,p,q] : Set ℝ²) := by
      unfold Collinear
      rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
      exact collinear_pair ℝ p q
    exact h.subset (fun p hp => (mem_filter.mp hp).2)
  have cross (L) (hL : L ∈ Ls) (M) (hM : M ∈ Ls) (hne : L ≠ M) :
      (block L ∩ block M).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    have back (x) (K) (hx : x ∈ block K) : coord.symm x ∈ K := by
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      simpa using (mem_filter.mp hy).2
    have diff := coord.symm.injective.ne ne
    exact hne ((line_through (line_mem hL) (back a L (mem_inter.mp ha).1)
      (back b L (mem_inter.mp hb).1) diff).symm.trans
      (line_through (line_mem hM) (back a M (mem_inter.mp ha).2) (back b M (mem_inter.mp hb).2) diff))
  have inj : Set.InjOn block (Ls : Set _) := by
    intro L hL M hM eq
    by_contra ne
    have c := cross L hL M hM ne
    rw [← eq,inter_self,(props L hL).2.1] at c
    omega
  have bound := hN P (Ls.image block) (by simpa [P] using large) (cap_map S cap)
    (fun e he => by obtain ⟨L,hL,rfl⟩ := mem_image.mp he; exact props L hL)
    (fun e he f hf ne => by
      obtain ⟨L,hL,rfl⟩ := mem_image.mp he
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hf
      exact cross L hL M hM (fun eq => ne (congrArg block eq)))
  rw [card_image_of_injOn inj] at bound
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
  simpa [P,Ls] using bound.le

theorem erdos_of_green_four (green : GreenFour) (cover : CoverLoss) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := official_bound green cover ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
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

theorem erdos_of_green (green : type_of% @Green69.green_69) (cover : CoverLoss) :
    type_of% @Erdos101.erdos_101 := erdos_of_green_four (green 4) cover

end GreenIteration
#print axioms GreenIteration.erdos_of_green
