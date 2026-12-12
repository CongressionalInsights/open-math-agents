import SweepCost

/-!
# A finite accounting of motion into consecutive rank intervals
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {m b k n i j : ℕ}

def tent (m b r : ℕ) := m - (m*b-r) - (r+1-(m*b+m))

lemma tent_full (mp : 0 < m) (r : ℕ) : tent m (r/m) r = m := by
  have a := Nat.mul_div_le r m
  have d := Nat.lt_mul_div_succ r mp
  rw [mul_add,mul_one] at d
  unfold tent
  omega

lemma tent_move (m b r t : ℕ) : tent m b t - tent m b r ≤ Nat.dist r t := by
  unfold tent Nat.dist
  omega

lemma tent_blocks (mp : 0 < m) (B : Finset ℕ) (r t : ℕ) :
    ∑ b ∈ B, (tent m b t - tent m b r) ≤ 3 * Nat.dist r t := by
  let U := B.filter fun b => 0 < tent m b t
  have sub : U ⊆ Ico (t/m-1) (t/m+2) := by
    intro a ha
    have h := (mem_filter.mp ha).2
    unfold tent at h
    have l : t/m < a + 2 := by
      rw [Nat.div_lt_iff_lt_mul mp, mul_comm, mul_add, mul_two]
      omega
    have d : t < m*(t/m + 1) := Nat.lt_mul_div_succ t mp
    have u : a < t/m + 2 := by
      apply (Nat.mul_lt_mul_left mp).mp
      rw [mul_add,mul_one] at d
      rw [mul_add,mul_two]
      omega
    exact mem_Ico.mpr ⟨by omega,u⟩
  have sz : U.card ≤ 3 := (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)
  rw [← sum_subset (filter_subset _ B : U ⊆ B) (by
    intro a ha no
    have t0 : ¬ 0 < tent m a t := fun e => no (mem_filter.mpr ⟨ha,e⟩)
    omega)]
  exact (sum_le_sum (fun a _ => tent_move m a r t)).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ sz)

def stock (A : Finset P) (f : ℕ → P → ℝ) (m b i : ℕ) (p : P) :=
  tent m b (rank A f i p)

def growth (A : Finset P) (f : ℕ → P → ℝ) (m b i : ℕ) (p : P) :=
  stock A f m b (i+1) p - stock A f m b i p

def clock (A : Finset P) (f : ℕ → P → ℝ) (m b n : ℕ) :=
  ∑ i ∈ range n, ∑ p ∈ A, growth A f m b i p

theorem clocks_le (mp : 0 < m) (s : Once f) (A : Finset P) (B : Finset ℕ) (n : ℕ) :
    ∑ b ∈ B, clock A f m b n ≤ 3*A.card^2 := by
  unfold clock
  simp only [sum_comm (s := B)]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 3*A.card) (fun p _ => ?_)).trans (by
    rw [sum_const,smul_eq_mul];exact le_of_eq (by ring))
  refine (sum_le_sum (fun i _ => tent_blocks mp B (rank A f i p) (rank A f (i+1) p))).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (rank_cost s A p n)


end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.clocks_le
