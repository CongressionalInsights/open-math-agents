import Std

namespace Green69PairWeights

/-- The ordered pairs on a line with at most one covered mark
are at most three times its ordered pairs of uncovered marks. -/
theorem one_hit (s u : Nat) (h : 3 ≤ s) (hu : s ≤ u + 1) :
    s * (s - 1) ≤ 3 * (u * (u - 1)) := by
  have hs : s - 1 ≤ u := by omega
  have hb : s - 2 ≤ u - 1 := by omega
  have h3 : s ≤ 3 * (s - 2) := by omega
  calc
    s * (s - 1) ≤ (3 * (s - 2)) * (s - 1) := Nat.mul_le_mul_right _ h3
    _ = 3 * ((s - 1) * (s - 2)) := by grind
    _ ≤ 3 * (u * (u - 1)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hs hb)

/-- A factor's ordered pairs are bounded by its size times the largest size. -/
theorem factor_bound (a maxSize : Nat) (h : a ≤ maxSize) :
    a * (a - 1) ≤ maxSize * a := by
  rw [Nat.mul_comm a (a - 1)]
  exact Nat.mul_le_mul_right a (by omega)

end Green69PairWeights
