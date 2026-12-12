import SweepBands

/-!
# A bounded number of distinct labels in each part of a sweep
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {m b k n i j : ℕ}

def Limited (A : Finset P) (f : ℕ → P → ℝ) (k : ℕ) :=
  ∀ i y, (A.filter (fun p => f i p = y)).card ≤ k

lemma ranks_limited (cap : Limited A f k) (i r : ℕ) :
    (A.filter (fun p => rank A f i p = r)).card ≤ k := by
  let T := A.filter (fun p => rank A f i p = r)
  change T.card ≤ k
  rcases T.eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,card_empty]
    omega
  have ⟨a,d⟩ := mem_filter.mp hp
  refine (card_le_card ?_).trans (cap i (f i p))
  intro q hq
  obtain ⟨c,g⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨c,?_⟩
  rcases lt_trichotomy (f i q) (f i p) with l | eq | l
  · exact absurd (rank_lt c l) (by omega)
  · exact eq
  exact absurd (rank_lt a l) (by omega)

lemma initial (cap : Limited A f k) (m b i : ℕ) :
    ∑ p ∈ A, stock A f m b i p ≤ 3*k*m^2 := by
  let T := A.filter fun p => 0 < stock A f m b i p
  let R := Ico (m*b-m) (m*b+2*m)
  have maps : Set.MapsTo (rank A f i) (↑T) (↑R) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    unfold stock tent at h
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have size : T.card ≤ (3*m)*k := by
    rw [card_eq_sum_card_fiberwise maps]
    refine (sum_le_sum (g := fun _ => k) (fun r _ =>
      (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (ranks_limited cap i r))).trans ?_
    rw [sum_const,smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    unfold R
    rw [Nat.card_Ico]
    omega
  rw [← sum_subset (filter_subset _ A : T ⊆ A) (by
    intro p hp no
    have h : ¬0 < stock A f m b i p := fun e => no (mem_filter.mpr ⟨hp,e⟩)
    omega)]
  have small (p : P) (_ : p ∈ T) : stock A f m b i p ≤ m := by
    unfold stock tent
    omega
  refine (sum_le_sum small).trans ?_
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ size).trans_eq (by ring)

lemma stock_le {p : P} (h : i ≤ j) :
    stock A f m b j p ≤ stock A f m b i p + ∑ u ∈ Ico i j, growth A f m b u p := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [sum_Ico_succ_top hj]
    unfold growth
    unfold growth at ih
    omega

def tag (A : Finset P) (f : ℕ → P → ℝ) (m b i : ℕ) := clock A f m b i / m^2

lemma clock_mono (A : Finset P) (f : ℕ → P → ℝ) (m b : ℕ) :
    Monotone (clock A f m b) :=
  fun _ _ hj => sum_le_sum_of_subset (range_mono hj)

lemma between (mp : 0 < m) (h : i ≤ j) (e : tag A f m b i = tag A f m b j) :
    ∑ u ∈ Ico i j, ∑ p ∈ A, growth A f m b u p ≤ m^2 := by
  have low := Nat.mul_div_le (clock A f m b i) (m^2)
  have high := Nat.lt_mul_div_succ (clock A f m b j) (pow_pos mp 2)
  unfold tag at e
  rw [← e,mul_add,mul_one] at high
  have eq : clock A f m b i + (∑ u ∈ Ico i j, ∑ p ∈ A, growth A f m b u p) =
      clock A f m b j := sum_range_add_sum_Ico _ h
  omega

theorem distinct_labels (cap : Limited A f k) (mp : 0 < m) (b : ℕ)
    (T : Finset P) (sub : T ⊆ A) (idx : P → ℕ)
    (atRank : ∀ p ∈ T, rank A f (idx p) p / m = b)
    (same : ∀ p ∈ T, ∀ q ∈ T, tag A f m b (idx p) = tag A f m b (idx q)) :
    T.card ≤ (3*k+1)*m := by
  rcases T.eq_empty_or_nonempty with e|t
  · simp [e]
  obtain ⟨p,hp,lo⟩ := T.exists_min_image idx t
  obtain ⟨q,hq,hi⟩ := T.exists_max_image idx t
  have each (r : P) (hr : r ∈ T) : m ≤ stock A f m b (idx p) r +
      ∑ u ∈ Ico (idx p) (idx q), growth A f m b u r := by
    have full : stock A f m b (idx r) r = m := by
      unfold stock
      rw [← atRank r hr]
      exact tent_full mp _
    exact (full.ge.trans (stock_le (lo r hr))).trans (Nat.add_le_add_left
      (sum_le_sum_of_subset (Ico_subset_Ico le_rfl (hi r hr))) _)
  have s := (sum_le_sum each).trans (sum_le_sum_of_subset sub)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_comm (s := A)] at s
  apply Nat.le_of_mul_le_mul_right _ mp
  exact s.trans ((Nat.add_le_add (initial cap m b _) (between mp (lo q hq)
    (same p hp q hq))).trans_eq (by ring))

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.distinct_labels
