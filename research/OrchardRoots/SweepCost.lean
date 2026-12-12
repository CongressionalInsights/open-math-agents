import Mathlib

/-!
# Total variation of ranks under a sweep of linear functions
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section


variable {i : ℕ} {P : Type} {A : Finset P} {f : ℕ → P → ℝ}

def below (f : ℕ → P → ℝ) (i : ℕ) (p q : P) : ℕ := if f i q < f i p then 1 else 0

def rank (A : Finset P) (f : ℕ → P → ℝ) (i : ℕ) (p : P) : ℕ :=
  ∑ q ∈ A, below f i p q

lemma rank_card (A : Finset P) (f : ℕ → P → ℝ) (i : ℕ) (p : P) :
    rank A f i p = (A.filter fun q => f i q < f i p).card := by
  simp [rank,below]

lemma rank_le (A : Finset P) (f : ℕ → P → ℝ) (i : ℕ) (p : P) :
    rank A f i p ≤ A.card := by
  rw [rank_card]
  exact card_filter_le ..

lemma same_level {p q : P} (eq : f i p = f i q) :
    rank A f i p = rank A f i q := by
  rw [rank_card,rank_card,eq]

lemma rank_lt {p q : P} (hp : p ∈ A) (lt : f i p < f i q) :
    rank A f i p < rank A f i q := by
  rw [rank_card,rank_card]
  apply card_lt_card
  constructor
  · intro r hr
    obtain ⟨m,h⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨m,h.trans lt⟩
  intro sub
  exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hp,lt⟩))).2

def Once (f : ℕ → P → ℝ) := ∀ p q, Monotone (fun i => below f i p q) ∨
  Antitone (fun i => below f i p q)

lemma linear_once (u v : P → ℝ) {t : ℕ → ℝ} (s : Monotone t) :
    Once (fun i p => u p+t i*v p) := by
  intro p q
  rcases le_total (v q) (v p) with a|a
  · left
    intro i j h
    have d := mul_nonneg (sub_nonneg.mpr (s h)) (sub_nonneg.mpr a)
    simp only [below]
    split_ifs <;> first | omega | nlinarith
  right
  intro i j h
  have d := mul_nonneg (sub_nonneg.mpr (s h)) (sub_nonneg.mpr a)
  simp only [below]
  split_ifs <;> first | omega | nlinarith

def cost (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, Nat.dist (g i) (g (i+1))

lemma cost_le (g : ℕ → ℕ) (n : ℕ) (bd : ∀ i, g i ≤ 1) (h : Monotone g ∨ Antitone g) :
    cost g n ≤ 1 := by
  have eq : cost g n = Nat.dist (g 0) (g n) := by
    induction n with
    | zero => simp [cost]
    | succ n ih =>
      unfold cost at *
      rw [sum_range_succ,ih]
      have ordered (a b c : ℕ) (d : a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a) :
          Nat.dist a b + Nat.dist b c = Nat.dist a c := by
        unfold Nat.dist
        omega
      apply ordered
      rcases h with t|t
      · exact Or.inl ⟨t (Nat.zero_le n), t (Nat.le_succ n)⟩
      exact Or.inr ⟨t (Nat.le_succ n), t (Nat.zero_le n)⟩
  rw [eq]
  have a := bd 0
  have b := bd n
  unfold Nat.dist
  omega

lemma dist_sum (A : Finset P) (u v : P → ℕ) :
    Nat.dist (∑ p ∈ A, u p) (∑ p ∈ A, v p) ≤ ∑ p ∈ A, Nat.dist (u p) (v p) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    rw [sum_insert hp,sum_insert hp,sum_insert hp]
    have h (a b c d : ℕ) : Nat.dist (a+c) (b+d) ≤ Nat.dist a b + Nat.dist c d := by
      unfold Nat.dist
      omega
    exact (h ..).trans (Nat.add_le_add_left ih _)

theorem rank_cost (s : Once f) (A : Finset P) (p : P) (n : ℕ) :
    cost (fun i => rank A f i p) n ≤ A.card := by
  unfold cost rank
  refine (sum_le_sum (s := range n) (fun i _ => dist_sum A (below f i p) (below f (i+1) p))).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 1) (fun q _ => cost_le (fun i => below f i p q) n ?_
    (s p q))).trans_eq (by simp)
  intro i
  unfold below
  split <;> omega

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.linear_once
#print axioms OrchardRoots.Sweep.rank_cost
