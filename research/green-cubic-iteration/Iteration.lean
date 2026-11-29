import FormalConjectures.GreensOpenProblems.«69»
import FormalConjectures.ErdosProblems.«101»

/-! Ben Green's iteration from Problem 71. The geometric estimate for a fixed
union of cubics is a separate hypothesis throughout. -/
namespace GreenIteration
open Green69 Finset EuclideanGeometry Filter Asymptotics
open scoped Classical EuclideanGeometry Real

abbrev Point := ℝ × ℝ
abbrev Poly := MvPolynomial (Fin 2) ℝ
def cubic (f : Poly) := f ≠ 0 ∧ f.totalDegree ≤ 3
def vanishes (f : Poly) (p : Point) := MvPolynomial.eval ![p.1,p.2] f = 0
noncomputable def residual (P : Finset Point) (C : Finset Poly) :=
  P.filter fun p => ∀ f ∈ C, ¬vanishes f p

/-- Counting the ordered pairs contributed by the original indices in F.
Their residual blocks can have different sizes. -/
theorem six_pairs {I : Type*} (R : Finset Point) (F : Finset I) (block : I → Finset Point)
    (inside : ∀ e ∈ F, block e ⊆ R)
    (three : ∀ e ∈ F, 3 ≤ (block e).card)
    (col : ∀ e ∈ F, Collinear ℝ (block e : Set Point))
    (linear : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ((block e) ∩ (block f)).card ≤ 1) :
    6*F.card ≤ numPairsWithThird R := by
  classical
  let pairs (e : I) := (block e).offDiag
  have dis : (F : Set I).PairwiseDisjoint pairs := by
    intro e he f hf ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,b,ab⟩ := mem_offDiag.mp hp
    obtain ⟨a',b',_⟩ := mem_offDiag.mp hq
    exact ab (card_le_one.mp (linear e he f hf ne) _ (mem_inter.mpr ⟨a,a'⟩)
      _ (mem_inter.mpr ⟨b,b'⟩))
  have enough (e) (he : e ∈ F) : 6 ≤ (pairs e).card := by
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (three e he)
    have lower : T.offDiag ⊆ pairs e := by
      intro p hp
      obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
      exact mem_offDiag.mpr ⟨sub a,sub b,c⟩
    simpa [offDiag_card,sz] using card_le_card lower
  calc
    _ = ∑ _e ∈ F, 6 := by simp [mul_comm]
    _ ≤ ∑ e ∈ F, (pairs e).card := sum_le_sum enough
    _ = (F.biUnion pairs).card := (card_biUnion dis).symm
    _ ≤ _ := by
      apply card_le_card
      intro p hp
      obtain ⟨e,he,hp⟩ := mem_biUnion.mp hp
      obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hp
      have third : ∃ z ∈ block e, z ≠ p.1 ∧ z ≠ p.2 := by
        by_contra! no
        have sub : block e ⊆ {p.1,p.2} := by
          intro z hz
          by_cases h : z = p.1
          · simp [h]
          · simp [no z hz h]
        have hle := (card_le_card sub).trans (Finset.card_le_two)
        have := three e he
        omega
      obtain ⟨z,hz,h₁,h₂⟩ := third
      exact mem_filter.mpr ⟨mem_product.mpr ⟨inside e he ha,inside e he hb⟩,
        hn,z,inside e he hz,h₁,h₂,(col e he).mem_affineSpan_of_mem_of_ne ha hb hz hn⟩

/-- Uniform paper input: at most eta*n^2 four-rich original lines have two
or more marks on a union of at most J cubics. Each four-mark block represents
one original line under the cap four. -/
def CoverLoss : Prop :=
  ∀ J : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (P : Finset Point)
    (E : Finset (Finset Point)), N ≤ P.card → AtMostOnLine 4 P →
    (∀ e ∈ E, e ⊆ P ∧ e.card = 4 ∧ Collinear ℝ (e : Set Point)) →
    ∀ C : Finset Poly, C.card ≤ J → (∀ f ∈ C, cubic f) →
      ((E.filter fun e => 2 ≤ (e \ residual P C).card).card : ℝ) ≤ η * (P.card : ℝ)^2

def GreenFour : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∀ R : Finset Point, AtMostOnLine 4 R →
    ρ*(R.card : ℝ)^2 ≤ numPairsWithThird R → ∃ T ⊆ R, c*R.card ≤ T.card ∧ OnCubic T

/-- At a fixed stage the six ordered pairs give both the original-scale
residual lower bound and enough density for the next invocation of Green. -/
theorem residual_pairs (P : Finset Point) (E : Finset (Finset Point)) (C : Finset Poly)
    (δ : ℝ) (dense : δ*(P.card : ℝ)^2 ≤ E.card)
    (blocks : ∀ e ∈ E, e ⊆ P ∧ e.card = 4 ∧ Collinear ℝ (e : Set Point))
    (linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (loss : ((E.filter fun e => 2 ≤ (e \ residual P C).card).card : ℝ)
      ≤ δ/2 * (P.card : ℝ)^2) :
    3*δ*(P.card : ℝ)^2 ≤ numPairsWithThird (residual P C) := by
  classical
  let R := residual P C
  let good := E.filter fun e => ¬ 2 ≤ (e \ R).card
  have pairs := six_pairs R good (fun e => e ∩ R)
    (fun _ _ => inter_subset_right) (fun e he => by
      obtain ⟨he,hu⟩ := mem_filter.mp he
      have card := (blocks e he).2.1
      have eq := card_sdiff_add_card_inter e R
      omega) (fun e he => (blocks e (mem_filter.mp he).1).2.2.subset inter_subset_left)
    (fun e he f hf ne => (card_le_card (inter_subset_inter (inter_subset_left (s₂ := R))
      (inter_subset_left (s₂ := R)))).trans (linear e (mem_filter.mp he).1 f (mem_filter.mp hf).1 ne))
  have parts := card_filter_add_card_filter_not (s := E) (fun e => 2 ≤ (e \ R).card)
  have parts' : ((E.filter fun e => 2 ≤ (e \ R).card).card : ℝ) + good.card = E.card := by
    exact_mod_cast parts
  have pairs' : 6*(good.card : ℝ) ≤ numPairsWithThird R := by exact_mod_cast pairs
  change ((E.filter fun e => 2 ≤ (e \ R).card).card : ℝ) ≤ _ at loss
  change _ ≤ (numPairsWithThird R : ℝ)
  linarith

theorem sparse_blocks (green : GreenFour) (cover : CoverLoss) (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ (P : Finset Point) (E : Finset (Finset Point)), N ≤ P.card →
      AtMostOnLine 4 P →
      (∀ e ∈ E, e ⊆ P ∧ e.card = 4 ∧ Collinear ℝ (e : Set Point)) →
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) →
      (E.card : ℝ) < δ*(P.card : ℝ)^2 := by
  classical
  let ρ := 3*δ
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨c,hc,extract⟩ := green ρ hr
  let gain := c * Real.sqrt ρ
  have hg : 0 < gain := mul_pos hc (Real.sqrt_pos.2 hr)
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/gain)
  obtain ⟨N,uniform⟩ := cover J (δ/2) (half_pos hd)
  refine ⟨max N 1,?_⟩
  intro P E large cap blocks linear
  have hn : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  by_contra! dense
  have iterate (j : ℕ) (hj : j ≤ J) : ∃ C : Finset Poly, C.card ≤ j ∧
      (∀ f ∈ C, cubic f) ∧
      ((residual P C).card : ℝ) + j*gain*P.card ≤ P.card := by
    induction j with
    | zero => exact ⟨∅,by simp,by simp,by simp [residual]⟩
    | succ j ih =>
      obtain ⟨C,hC,polys,remain⟩ := ih (by omega)
      let R := residual P C
      have hRP : R ⊆ P := filter_subset ..
      have pairs := residual_pairs P E C δ dense blocks linear
        (uniform P E (by omega) cap blocks C (by omega) polys)
      change ρ*(P.card : ℝ)^2 ≤ numPairsWithThird R at pairs
      have small : (R.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card hRP
      have ub : numPairsWithThird R ≤ R.card^2 := by
        simpa [numPairsWithThird,pow_two] using card_filter_le (R ×ˢ R)
          (fun p => p.1 ≠ p.2 ∧ ∃ z ∈ R, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2])
      have lower : Real.sqrt ρ * P.card ≤ R.card := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt hr.le]
        exact pairs.trans (by exact_mod_cast ub)
      obtain ⟨T,sub,hT,f,hf,deg,zeros⟩ := extract R (fun B hb => cap B (hb.trans hRP))
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 2) hr.le).trans pairs)
      have Tsize : gain*P.card ≤ T.card := by
        rw [show gain*P.card = c*(Real.sqrt ρ * P.card) by dsimp [gain]; ring]
        exact (mul_le_mul_of_nonneg_left lower hc.le).trans hT
      have kept : residual P (insert f C) ⊆ R \ T := by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,fun g hg => hp' g (mem_insert_of_mem hg)⟩,
          fun h => hp' f (mem_insert_self ..) (zeros p h)⟩
      have drop : (residual P (insert f C)).card + T.card ≤ R.card := by
        have h := card_le_card kept
        rw [card_sdiff_of_subset sub] at h
        have := card_le_card sub
        omega
      have drop' : ((residual P (insert f C)).card : ℝ) + T.card ≤ R.card := by exact_mod_cast drop
      refine ⟨insert f C,(card_insert_le ..).trans (by omega),?_,?_⟩
      · exact fun g hg => (mem_insert.mp hg).elim (fun h => h ▸ ⟨hf,deg⟩) (polys g)
      · change (R.card : ℝ) + j*gain*P.card ≤ P.card at remain
        push_cast
        nlinarith only [drop',Tsize,remain]
  obtain ⟨C,_,_,bound⟩ := iterate J le_rfl
  have big := (div_lt_iff₀ hg).mp hJ
  have boom := mul_lt_mul_of_pos_right big hn
  linarith [show (0:ℝ) ≤ (residual P C).card by positivity]

end GreenIteration
#print axioms GreenIteration.sparse_blocks
