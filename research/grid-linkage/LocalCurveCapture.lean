import Mathlib
import FormalConjectures.ErdosProblems.«101»

/-! Choosing four local sets which contain all the original marks of many lines. -/

namespace LocalCurveCapture

open scoped Classical

/-- Each ordered pair determines only one line. The target set may vary with the pin. -/
theorem marked_join_bound {V L : Type*} [DecidableEq L]
    (edges : Finset L) (pins : Finset V) (targets : V → Finset V) (join : V → V → L)
    (k : ℕ) (witness : ∀ e ∈ edges, ∃ p ∈ pins, ∃ q ∈ targets p, join p q = e)
    (cap : ∀ p ∈ pins, (targets p).card ≤ k) : edges.card ≤ pins.card * k := by
  let imageAt := fun p => (targets p).image (join p)
  have sub : edges ⊆ pins.biUnion imageAt := by
    intro e he
    obtain ⟨p, hp, q, hq, h⟩ := witness e he
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨q, hq, h⟩⟩
  exact (Finset.card_le_card sub).trans <|
    Finset.card_biUnion_le_card_mul pins imageAt k fun p hp =>
      Finset.card_image_le.trans (cap p hp)

/-- If every mark on the retained lines belongs to at least s local sets,
one ordered choice of four pins captures the four marks simultaneously. -/
theorem four_pin_average {V L : Type*} [DecidableEq V]
    (pins : Finset V) (edges : Finset L) (mark : L → Fin 4 → V) (hits : V → Finset V)
    (s : ℕ) (nonempty : pins.Nonempty)
    (depth : ∀ e ∈ edges, ∀ i, s ≤ (pins.filter (fun p => mark e i ∈ hits p)).card) :
    ∃ f : Fin 4 → V, (∀ i, f i ∈ pins) ∧ edges.card * s^4 ≤
      pins.card^4 * (edges.filter (fun e => ∀ i, mark e i ∈ hits (f i))).card := by
  classical
  let choices := Fintype.piFinset (fun _ : Fin 4 => pins)
  let covers := fun (e : L) (f : Fin 4 → V) => ∀ i, mark e i ∈ hits (f i)
  obtain ⟨p, hp⟩ := nonempty
  have hn : choices.Nonempty := ⟨fun _ => p, Fintype.mem_piFinset.mpr (fun _ => hp)⟩
  obtain ⟨best, hbest, maximum⟩ :=
    choices.exists_max_image (fun f => (edges.bipartiteBelow covers f).card) hn
  refine ⟨best, Fintype.mem_piFinset.mp hbest, ?_⟩
  have lower (e : L) (he : e ∈ edges) : s^4 ≤ (choices.bipartiteAbove covers e).card := by
    have eq : choices.bipartiteAbove covers e =
        Fintype.piFinset (fun i => pins.filter (fun p => mark e i ∈ hits p)) := by
      ext f
      simp only [choices, covers, Finset.mem_bipartiteAbove, Fintype.mem_piFinset,
        Finset.mem_filter]
      exact forall_and.symm
    rw [eq, Fintype.card_piFinset]
    calc
      s^4 = ∏ _i : Fin 4, s := by simp
      _ ≤ _ := Finset.prod_le_prod' (fun i _ => depth e he i)
  have h := Finset.card_mul_le_card_mul covers lower maximum
  simpa [choices, covers, Finset.bipartiteBelow] using h

/-- For every integer threshold k, one union of four local sets captures the
indicated number of complete original lines. The witnesses for a mark are
pins on that very line, as expressed by the equation involving join. -/
theorem local_to_four {V L : Type*} [DecidableEq V] [DecidableEq L]
    (pins : Finset V) (edges : Finset L) (join : V → V → L)
    (mark : L → Fin 4 → V) (hits : V → Finset V) (k : ℕ) (nonempty : pins.Nonempty)
    (marked : ∀ e ∈ edges, ∀ i, mark e i ∈ pins)
    (witness : ∀ e ∈ edges, ∀ i, ∃ p ∈ pins, mark e i ∈ hits p ∧ join p (mark e i) = e) :
    ∃ f : Fin 4 → V, (∀ i, f i ∈ pins) ∧
      (edges.card - pins.card * k) * (k+1)^4 ≤
        pins.card^4 * (edges.filter (fun e => ∀ i, mark e i ∈ hits (f i))).card := by
  classical
  let sources := fun q : V => pins.filter (fun p => q ∈ hits p)
  let good := edges.filter (fun e => ∀ i, k < (sources (mark e i)).card)
  let light := fun q : V => if (sources q).card ≤ k then sources q else ∅
  have small : (edges \ good).card ≤ pins.card * k := by
    apply marked_join_bound (edges \ good) pins light (fun q p => join p q) k
    · intro e he
      obtain ⟨he, hbad⟩ := Finset.mem_sdiff.mp he
      have bad : ¬ ∀ i, k < (sources (mark e i)).card :=
        fun h => hbad (Finset.mem_filter.mpr ⟨he, h⟩)
      obtain ⟨i, hi⟩ := not_forall.mp bad
      obtain ⟨p, hp, hit, eq⟩ := witness e he i
      refine ⟨mark e i, marked e he i, p, ?_, eq⟩
      simpa [light, le_of_not_gt hi, sources] using And.intro hp hit
    · intro q _
      by_cases h : (sources q).card ≤ k <;> simp [light, h]
  have split : (edges \ good).card + good.card = edges.card :=
    Finset.card_sdiff_add_card_eq_card (show good ⊆ edges from Finset.filter_subset _ _)
  have kept : edges.card - pins.card * k ≤ good.card := by omega
  obtain ⟨f, hf, best⟩ := four_pin_average pins good mark hits (k+1) nonempty
    (fun e he i => (Finset.mem_filter.mp he).2 i)
  refine ⟨f, hf, (Nat.mul_le_mul_right _ kept).trans (best.trans ?_)⟩
  apply Nat.mul_le_mul_left
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ edges))

/-- To cover a designated set up to fewer than r exceptions, it suffices to
explain more than one pin budget of entering lines for each of its r-subsets. -/
theorem inward_cut_near_cover {V L : Type*} [DecidableEq V] [DecidableEq L]
    (pins designated covered : Finset V) (hits : V → Finset V) (join : V → V → L)
    (entering : Finset V → Finset L) (r k : ℕ)
    (light : ∀ p ∈ pins, (hits p \ covered).card ≤ k)
    (inward : ∀ A ⊆ designated, A.card = r → ∀ e ∈ entering A,
      ∃ p ∈ pins \ A, ∃ q ∈ A ∩ hits p, join p q = e)
    (many : ∀ A ⊆ designated, A.card = r → pins.card * k < (entering A).card) :
    (designated \ covered).card < r := by
  by_contra! h
  obtain ⟨A, ha, size⟩ := Finset.exists_subset_card_eq h
  have sub : A ⊆ designated := ha.trans Finset.sdiff_subset
  apply (many A sub size).not_ge
  apply marked_join_bound (entering A) pins (fun p => hits p \ covered) join k _ light
  intro e he
  obtain ⟨p, hp, q, hq, eq⟩ := inward A sub size e he
  obtain ⟨haq, hit⟩ := Finset.mem_inter.mp hq
  exact ⟨p, (Finset.mem_sdiff.mp hp).1, q,
    Finset.mem_sdiff.mpr ⟨hit, (Finset.mem_sdiff.mp (ha haq)).2⟩, eq⟩

private theorem fifth_power {m n c : ℕ} (hn : 0 < n)
    (h : (m - n * (m / (2*n))) * (m / (2*n) + 1)^4 ≤ n^4 * c) :
    m^5 ≤ 32 * n^8 * c := by
  let k := m / (2*n)
  have hk : 2 * (n*k) ≤ m := by
    simpa [k, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.div_mul_le_self m (2*n)
  have half : m ≤ 2 * (m - n*k) := by omega
  have up : m ≤ (2*n) * (k+1) := (Nat.lt_mul_div_succ m (by positivity : 0 < 2*n)).le
  calc
    m^5 = m * m^4 := by ring
    _ ≤ (2 * (m - n*k)) * ((2*n) * (k+1))^4 :=
      Nat.mul_le_mul half (Nat.pow_le_pow_left up 4)
    _ = (32 * n^4) * ((m - n*k) * (k+1)^4) := by ring
    _ ≤ (32 * n^4) * (n^4 * c) := Nat.mul_le_mul_left _ h
    _ = 32 * n^8 * c := by ring

open EuclideanGeometry MvPolynomial

/-- On genuine four-point lines in the real plane, directed local witnesses
for all four marks give one curve of degree at most 4D. If there are m such
lines on n points, its zero set contains all four marks on at least
m⁵/(32 n⁸) of them. The statement imposes no ordering on the marks. -/
theorem four_curve_capture (S : Finset ℝ²) (edges : Finset (AffineSubspace ℝ ℝ²))
    (F : ℝ² → MvPolynomial (Fin 2) ℝ) (D : ℕ) (nonempty : S.Nonempty)
    (localDegree : ∀ p ∈ S, F p ≠ 0 ∧ (F p).totalDegree ≤ D)
    (original : ∀ e ∈ edges, e ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (witness : ∀ e ∈ edges, ∀ q ∈ S, q ∈ e →
      ∃ p ∈ S, p ∈ e ∧ p ≠ q ∧ eval (fun i => q i) (F p) = 0) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ 4*D ∧
      edges.card^5 ≤ 32 * S.card^8 *
        (edges.filter (fun e => ∀ q ∈ S, q ∈ e → eval (fun i => q i) G = 0)).card := by
  classical
  let members := fun (e : AffineSubspace ℝ ℝ²) => S.filter (fun x => x ∈ e)
  have four (e) (he : e ∈ edges) : (members e).card = 4 := by
    have eq : (↑(members e) : Set ℝ²) = (e : Set ℝ²) ∩ S := by
      ext q
      simp [members, and_comm]
    rw [← Set.ncard_coe_finset, eq]
    exact (original e he).2
  let idx (e) (he : e ∈ edges) := Finset.equivFinOfCardEq (four e he)
  let mark (e) (i : Fin 4) : ℝ² :=
    if he : e ∈ edges then ((idx e he).symm i).val else 0
  have marks (e) (he : e ∈ edges) :
      (∀ i, mark e i ∈ members e) ∧ (∀ q ∈ members e, ∃ i, mark e i = q) := by
    simp only [mark, dif_pos he]
    refine ⟨fun i => ((idx e he).symm i).property, ?_⟩
    intro q hq
    exact ⟨idx e he ⟨q, hq⟩, congrArg Subtype.val ((idx e he).symm_apply_apply ⟨q, hq⟩)⟩
  let hits := fun p => S.filter (fun q => eval (fun i => q i) (F p) = 0)
  let join := fun (p q : ℝ²) => line[ℝ, p, q]
  have onJoin (e) (he : e ∈ edges) (i) :
      ∃ p ∈ S, mark e i ∈ hits p ∧ join p (mark e i) = e := by
    obtain ⟨hq, hqe⟩ := Finset.mem_filter.mp ((marks e he).1 i)
    obtain ⟨p, hp, hpe, hne, zero⟩ := witness e he _ hq hqe
    refine ⟨p, hp, Finset.mem_filter.mpr ⟨hq, zero⟩, ?_⟩
    obtain ⟨⟨a, _, b, _, _, heq⟩, _⟩ := original e he
    rw [← heq] at hpe hqe hne ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpe hqe hne
  let k := edges.card / (2*S.card)
  obtain ⟨f, hf, count⟩ := local_to_four S edges join mark hits k nonempty
    (fun e he i => (Finset.mem_filter.mp ((marks e he).1 i)).1) onJoin
  let G := ∏ i : Fin 4, F (f i)
  refine ⟨G, Finset.prod_ne_zero_iff.mpr (fun i _ => (localDegree _ (hf i)).1), ?_, ?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i : Fin 4, (F (f i)).totalDegree ≤ ∑ _i : Fin 4, D :=
        Finset.sum_le_sum (fun i _ => (localDegree _ (hf i)).2)
      _ = 4*D := by simp
  · apply fifth_power (Finset.card_pos.mpr nonempty)
    apply count.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro e he
    obtain ⟨he, captured⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    intro q hq hqe
    obtain ⟨i, rfl⟩ := (marks e he).2 q (Finset.mem_filter.mpr ⟨hq, hqe⟩)
    change eval _ (∏ i : Fin 4, F (f i)) = 0
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.mem_filter.mp (captured i)).2

end LocalCurveCapture
