import Roots

/-! Iteration on the original two-dimensional points.
A purely combinatorial and asymptotic reduction. The two input statements
in the convex case are explicit, including sparsity for unions. -/
namespace OrchardRoots.Layers
open EuclideanGeometry OMA.R_Erdos101_erdos_101_R1 Asymptotics Filter Finset
open scoped Classical
noncomputable section

def InConvexPosition (T : Finset ℝ²) : Prop :=
  ∀ p ∈ T, p ∉ convexHull ℝ ((T.erase p : Finset ℝ²) : Set ℝ²)

/-- A linear-size subset. The points of this subset need not participate
in any of the triples counted in the hypothesis. -/
def Extract (good : Finset ℝ² → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      δ * (U.card : ℝ)^2 ≤ Green69.numPairsWithThird (U.image chart) →
        ∃ T ⊆ U, good T ∧ c * U.card ≤ T.card

inductive Pieces (good : Finset ℝ² → Prop) : ℕ → Finset ℝ² → Prop
  | nil : Pieces good 0 ∅
  | add {i : ℕ} {V T : Finset ℝ²} (hv : Pieces good i V) (ht : good T)
      (dis : Disjoint V T) : Pieces good (i+1) (V ∪ T)

/-- Having two marks inside any fixed finite number of disjoint pieces
is rare. This is an input to the reduction, not an axiom. -/
def Sparse (good : Finset ℝ² → Prop) : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ i ≤ k, ∀ V ⊆ S, Pieces good i V →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          2 ≤ (V.filter (fun p => p ∈ L)).card) → (B.card : ℝ) < δ * (S.card : ℝ)^2

/-- Current four-lines have at least three points left after previous removals.
The next piece therefore gains mass at the original scale. -/
lemma next_piece {good : Finset ℝ² → Prop} (extract : Extract good)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        3 ≤ (U.filter (fun p => p ∈ L)).card) →
        ∃ T ⊆ U, good T ∧ c*S.card ≤ T.card := by
  obtain ⟨c,hc,N,capture⟩ := extract δ hd
  obtain ⟨M, hM⟩ := exists_nat_gt ((N : ℝ) / δ)
  refine ⟨c*δ,mul_pos hc hd,M,?_⟩
  intro S U big sub cap A many lines
  have le : (U.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  have pairs := many.trans (Nat.cast_le (α := ℝ) |>.mpr (retained_pairs S U A lines))
  have mass : δ * (S.card : ℝ) ≤ U.card := by
    apply size_transfer hd (by positivity) (by positivity) le
    have h := rich_bound (U.image chart)
    rw [card_image_of_injective _ chart.injective] at h
    exact pairs.trans (by exact_mod_cast h)
  have large : N ≤ U.card := by
    have hnm : (N : ℝ) ≤ M * δ := ((div_lt_iff₀ hd).mp hM).le
    have hms : (M : ℝ) ≤ S.card := by exact_mod_cast big
    exact_mod_cast (hnm.trans (by nlinarith : (M : ℝ) * δ ≤ U.card))
  have inside : δ * (U.card : ℝ)^2 ≤ Green69.numPairsWithThird (U.image chart) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) hd.le).trans pairs
  obtain ⟨T,ht,hg,hm⟩ := capture U large (cap.subset sub) inside
  rw [mul_assoc]
  exact ⟨T, ht, hg, (mul_le_mul_of_nonneg_left mass hc.le).trans hm⟩

theorem erdos_of_pieces {good : Finset ℝ² → Prop} (extract : Extract good)
    (sparse : Sparse good) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hε
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  obtain ⟨c,hc,N,hget⟩ := next_piece extract δ hd
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  obtain ⟨M,hfew⟩ := sparse k δ hd
  let K := max 1 (max N M)
  have hbound (S : Finset ℝ²) (hn : K ≤ S.card) (cap : NonCollinearFor 5 (S : Set ℝ²)) :
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ)^2 := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
    by_contra! hlarge
    have sn : 0 < (S.card : ℝ) := by
      exact_mod_cast (show 0 < S.card from (le_max_left ..).trans hn)
    have nN : N ≤ S.card := (le_max_left ..).trans ((le_max_right ..).trans hn)
    have nM : M ≤ S.card := (le_max_right ..).trans ((le_max_right ..).trans hn)
    let A := (four_lines_finite S).toFinset
    have allfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun _ h => (four_lines_finite S).mem_toFinset.mp h
    have build (i : ℕ) (hi : i ≤ k) :
        ∃ V ⊆ S, Pieces good i V ∧ (i : ℝ) * (c*S.card) ≤ V.card := by
      induction i with
      | zero => exact ⟨∅,empty_subset _,.nil,by simp⟩
      | succ i ih =>
        obtain ⟨V,hv,pv,mv⟩ := ih (by omega)
        let B := A.filter (fun L => 2 ≤ (V.filter (fun p => p ∈ L)).card)
        have small := hfew S nM cap i (by omega) V hv pv B (fun L hL =>
          ⟨allfour L (mem_filter.mp hL).1, (mem_filter.mp hL).2⟩)
        have enough : δ * (S.card : ℝ)^2 ≤ (A \ B).card := by
          have split : ((A \ B).card : ℝ) + B.card = A.card := by
            exact_mod_cast card_sdiff_add_card_eq_card (show B ⊆ A from filter_subset ..)
          change ε * (S.card : ℝ)^2 < A.card at hlarge
          unfold δ at *
          linarith only [hlarge,small,split]
        have keep : ∀ L ∈ A \ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            3 ≤ ((S \ V).filter (fun p => p ∈ L)).card := by
          intro L hL
          obtain ⟨ha,hb⟩ := mem_sdiff.mp hL
          have low : ¬ 2 ≤ (V.filter (fun p => p ∈ L)).card :=
            fun h => hb (mem_filter.mpr ⟨ha,h⟩)
          have split : ((S \ V).filter (fun p => p ∈ L)).card +
              (V.filter (fun p => p ∈ L)).card = 4 := by
            rw [← four_points (allfour L ha)]
            have eq : (S \ V).filter (fun p => p ∈ L) =
                (S.filter (fun p => p ∈ L)) \ (V.filter (fun p => p ∈ L)) := by
              ext p
              constructor
              · intro h
                obtain ⟨hs,hl⟩ := mem_filter.mp h
                obtain ⟨hs',hv'⟩ := Finset.mem_sdiff.mp hs
                exact Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs',hl⟩,
                  fun hh => hv' (mem_filter.mp hh).1⟩
              · intro h
                obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
                obtain ⟨hs,hl⟩ := mem_filter.mp h₁
                exact mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,
                  fun hh => h₂ (mem_filter.mpr ⟨hh,hl⟩)⟩,hl⟩
            rw [eq, card_sdiff_add_card_eq_card (filter_subset_filter _ hv)]
          exact ⟨allfour L ha,by omega⟩
        obtain ⟨T,ht,hg,mt⟩ := hget S (S \ V) nN sdiff_subset cap (A \ B) enough keep
        have dis : Disjoint V T := disjoint_left.mpr fun _ hv' ht' => (mem_sdiff.mp (ht ht')).2 hv'
        refine ⟨V ∪ T, union_subset hv (ht.trans sdiff_subset), .add pv hg dis, ?_⟩
        rw [card_union_of_disjoint dis]
        push_cast
        linarith only [mv,mt]
    obtain ⟨V,hv,_,mass⟩ := build k le_rfl
    have bound := mass.trans (Nat.cast_le.mpr (card_le_card hv))
    have hkc : 1 < (k:ℝ)*c := (div_lt_iff₀ hc).mp hk
    exact (not_le_of_gt (by simpa only [one_mul,mul_assoc] using
      mul_lt_mul_of_pos_right hkc sn : (S.card : ℝ) < (k:ℝ)*(c*S.card))) bound
  filter_upwards [eventually_ge_atTop K] with n hn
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

theorem convex_reduction (extract : Extract InConvexPosition)
    (sparse : Sparse InConvexPosition) : type_of% @Erdos101.erdos_101 :=
  erdos_of_pieces extract sparse

#print axioms erdos_of_pieces
#print axioms convex_reduction
end
end OrchardRoots.Layers
