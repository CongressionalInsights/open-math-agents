import Roots

/-!
Four-point lines with at least two marks in a fixed algebraic set.
The marking and iteration argument is adapted from ubuwaits' Erdos101 R1,
blob as in prepare.py. This version uses the proved external-secant input
on the original restricted family, with no global capture hypothesis.
-/
namespace OrchardRoots.Secants
open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset

noncomputable def hits (S : Finset ℝ²) (P : MvPolynomial (Fin 2) ℝ)
    (L : AffineSubspace ℝ ℝ²) : Prop :=
  2 ≤ (S.filter (fun p => p ∈ L ∧ eval (fun i => p i) P = 0)).card

lemma secant_heavy (D : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ hits S P L) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card := by
  obtain ⟨e,c,hc,N,hN⟩ := OMA.ExternalSecantsSolution D (τ/2) (half_pos hτ)
  refine ⟨max D e, min (τ/2) c, lt_min (half_pos hτ) hc, N, ?_⟩
  intro S T hn hTS hcap P hP hd ht hstars
  by_cases h : (τ/2)*S.card ≤ (T.filter (fun p => eval (fun i => p i) P = 0)).card
  · exact ⟨P,hP,hd.trans (le_max_left ..),
      (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)).trans h⟩
  let W := T.filter (fun p => eval (fun i => p i) P ≠ 0)
  have hw : W ⊆ T := Finset.filter_subset ..
  have mass : (τ/2)*S.card ≤ W.card := by
    have he : ((T.filter (fun p => eval (fun i => p i) P = 0)).card : ℝ) +
        W.card = T.card := by
      dsimp only [W, Ne]
      exact_mod_cast Finset.card_filter_add_card_filter_not
        (s := T) (fun p => eval (fun i => p i) P = 0)
    linarith
  obtain ⟨G,hG,hdeg,hgood⟩ := hN S W hn (hw.trans hTS) hcap P hP hd
    (fun _ hp => (Finset.mem_filter.mp hp).2) mass (by
      intro p hp
      obtain ⟨A,hA,ha⟩ := hstars p (hw hp)
      exact ⟨A,(mul_le_mul_of_nonneg_right (half_le_self hτ.le) (Nat.cast_nonneg _)).trans hA,ha⟩)
  exact ⟨G,hG,hdeg.trans (le_max_right ..),
    ((mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _)).trans hgood).trans
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hw))⟩

lemma capture_mark (D : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
        (mark : AffineSubspace ℝ ℝ² → ℝ²),
        N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D → (∀ L ∈ A, hits S P L) →
        (∀ L ∈ A, mark L ∈ S ∧ mark L ∈ L) →
        δ * (S.card : ℝ)^2 ≤ A.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ L ∈ B, eval (fun i => mark L i) F = 0 := by
  let τ := δ / 2
  have hτ : 0 < τ := half_pos hδ
  obtain ⟨d, c, hc, N, hinv⟩ := secant_heavy D τ hτ
  refine ⟨d, c * τ, mul_pos hc hτ, max N 1, ?_⟩
  intro S A mark hN hS hA P hP hD hon hmark hdense
  let n : ℝ := S.card
  have hn : 0 < n := by
    have := (le_max_right N 1).trans hN
    dsimp [n]
    exact_mod_cast (show 0 < S.card by omega)
  let fiber := fun p : ℝ² => A.filter (fun L => mark L = p)
  let w := fun p : ℝ² => ((fiber p).card : ℝ)
  let T := S.filter (fun p => τ * n ≤ w p)
  have hTS : T ⊆ S := Finset.filter_subset ..
  have hmaps : Set.MapsTo mark (A : Set (AffineSubspace ℝ ℝ²)) (S : Set ℝ²) :=
    fun L hL => (hmark L hL).1
  have hsum : ∑ p ∈ S, w p = (A.card : ℝ) := by
    dsimp [w, fiber]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcap (p) (hp : p ∈ S) : w p ≤ n := by
    have hsub : fiber p ⊆ A.filter (fun L => p ∈ L) := by
      intro L hL
      obtain ⟨hLA, hLp⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨hLA, hLp ▸ (hmark L hLA).2⟩
    have hcard := Finset.card_le_card hsub
    have hpencil := pencil_bound hA hp
    dsimp only [w, n]
    exact_mod_cast (show (fiber p).card ≤ S.card by omega)
  have hhot : τ * n ≤ (T.card : ℝ) := by
    have hTsum : (∑ p ∈ T, w p) ≤ T.card * n := by
      calc
        _ ≤ ∑ _p ∈ T, n := Finset.sum_le_sum fun p hp => hcap p (hTS hp)
        _ = _ := by simp
    have hlight : (∑ p ∈ S \ T, w p) ≤ n * (τ * n) := by
      calc
        _ ≤ ∑ _p ∈ S \ T, τ * n := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := Finset.mem_sdiff.mp hp
          exact le_of_not_ge fun h => hp'.2 (Finset.mem_filter.mpr ⟨hp'.1, h⟩)
        _ = ((S \ T).card : ℝ) * (τ * n) := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hτ.le hn.le)
          dsimp only [n]
          exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S) (t := T))
    have htotal := Finset.sum_sdiff hTS (f := w)
    rw [hsum] at htotal
    change δ * n^2 ≤ (A.card : ℝ) at hdense
    have htwice : δ = τ + τ := by dsimp [τ]; ring
    exact (le_of_mul_le_mul_right (a := n) (by nlinarith only [htotal, hlight, hTsum, hdense, htwice]) hn)
  have hstars (p) (hp : p ∈ T) :
      ∃ C : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ C.card ∧
        ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ hits S P L := by
    refine ⟨fiber p, (Finset.mem_filter.mp hp).2, ?_⟩
    intro L hL
    obtain ⟨hLA, heq⟩ := Finset.mem_filter.mp hL
    exact ⟨heq ▸ (hmark L hLA).2, hA L hLA, hon L hLA⟩
  obtain ⟨F, hF, hdeg, hmany⟩ :=
    hinv S T ((le_max_left N 1).trans hN) hTS hS P hP hD hhot hstars
  let G := T.filter (fun p => eval (fun i => p i) F = 0)
  let B := A.filter (fun L => mark L ∈ G)
  have hgoodmass : ∑ p ∈ G, w p = (B.card : ℝ) := by
    dsimp only [B, w, fiber]
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter A G mark
  refine ⟨F, hF, hdeg, B, Finset.filter_subset .., ?_, ?_⟩
  · change c * n ≤ (G.card : ℝ) at hmany
    calc
      (c * τ) * (S.card : ℝ)^2 = (c * n) * (τ * n) := by dsimp [n]; ring
      _ ≤ (G.card : ℝ) * (τ * n) := mul_le_mul_of_nonneg_right hmany (mul_nonneg hτ.le hn.le)
      _ = ∑ _p ∈ G, τ * n := by simp
      _ ≤ ∑ p ∈ G, w p := Finset.sum_le_sum fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      _ = _ := hgoodmass
  · intro L hL
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hL).2).2

/-- Repeatedly capture a designated point, retaining the lines captured earlier. -/
lemma capture_list (D : ℕ) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
        (mark : Fin k → AffineSubspace ℝ ℝ² → ℝ²),
        N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D → (∀ L ∈ A, hits S P L) →
        (∀ i, ∀ L ∈ A, mark i L ∈ S ∧ mark i L ∈ L) →
        δ * (S.card : ℝ)^2 ≤ A.card →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          ∃ B ⊆ A, η * (S.card : ℝ)^2 ≤ B.card ∧
            ∀ L ∈ B, ∀ i, eval (fun j => mark i L j) F = 0 := by
  induction k with
  | zero =>
    refine ⟨0, δ, hδ, 0, ?_⟩
    intro S A mark _ _ _ _ _ _ _ _ hA
    exact ⟨1, one_ne_zero, (by simp), A, Finset.Subset.rfl, hA, fun _ _ i => i.elim0⟩
  | succ k ih =>
    obtain ⟨d, α, hα, N, hfirst⟩ := ih
    obtain ⟨e, β, hβ, M, hlast⟩ := capture_mark D α hα
    refine ⟨d + e, β, hβ, max N M, ?_⟩
    intro S A mark hN hS hA P hP hD hon hp hdense
    obtain ⟨F, hF, hFd, B, hBA, hB, hroots⟩ :=
      hfirst S A (fun i => mark i.castSucc) ((le_max_left N M).trans hN)
        hS hA P hP hD hon (fun i => hp i.castSucc) hdense
    obtain ⟨G, hG, hGe, C, hCB, hC, hlastroot⟩ :=
      hlast S B (mark (Fin.last k)) ((le_max_right N M).trans hN) hS
        (fun L hL => hA L (hBA hL)) P hP hD (fun L hL => hon L (hBA hL)) (fun L hL => hp _ L (hBA hL)) hB
    refine ⟨F * G, mul_ne_zero hF hG, (totalDegree_mul F G).trans (Nat.add_le_add hFd hGe),
      C, hCB.trans hBA, hC, ?_⟩
    intro L hL i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hlastroot L hL]
    · simp [hroots L (hCB hL) j]

/-- Uniformly over curves of bounded degree, only o(n²) actual four-point lines
can contain even two points of the curve. -/
theorem few_secants (D : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ D →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ A, hits S P L) → (A.card : ℝ) < ε * (S.card : ℝ)^2 := by
  obtain ⟨d, η, hη, N, hcap⟩ := capture_list D 4 ε hε
  obtain ⟨M, halg⟩ := all_degrees_bound OMA.AllFourSolution d (η / 2) (half_pos hη)
  refine ⟨max (max N M) 1, ?_⟩
  intro S hn hS P hP hD A hA hon
  have hN := (le_max_left N M).trans ((le_max_left _ 1).trans hn)
  have hM := (le_max_right N M).trans ((le_max_left _ 1).trans hn)
  have hpos : 0 < (S.card : ℝ) := by
    have hh := (le_max_right (max N M) 1).trans hn
    exact_mod_cast (show 0 < S.card by omega)
  by_contra! hlarge
  obtain ⟨mark, hpoints, hcover⟩ := enumerate_four hA
  obtain ⟨F, hF, hdeg, B, hBA, hB, hzero⟩ := hcap S A mark hN hS hA P hP hD hon hpoints hlarge
  let T := S.filter (fun p => eval (fun j => p j) F = 0)
  have hTS : T ⊆ S := Finset.filter_subset ..
  have hsub : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    apply (four_lines_finite T).mem_toFinset.mpr
    apply mem_after_restriction hTS (hA L (hBA hL))
    intro p hp hpL
    obtain ⟨i, hi⟩ := hcover L (hBA hL) p hp hpL
    exact Finset.mem_filter.mpr ⟨hp, hi ▸ hzero L hL i⟩
  have hub := halg S.card hM T (Finset.card_le_card hTS) (hS.subset hTS) F hF hdeg
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hub
  have hcard : (B.card : ℝ) ≤ ((four_lines_finite T).toFinset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have himpossible := hB.trans (hcard.trans hub)
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hη) (sq_pos_of_pos hpos))) himpossible

#print axioms few_secants
end OrchardRoots.Secants
