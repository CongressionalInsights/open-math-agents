import Std

namespace Erdos101FixedDensityCover

/-- Four marked points contribute this many unordered outside and mixed pairs. -/
def outsidePairs (covered : Nat) : Nat :=
  (4 - covered) * (3 - covered) / 2

def mixedPairs (covered : Nat) : Nat :=
  covered * (4 - covered)

theorem outside_pair_budget (covered : Nat) (h : covered ≤ 1) :
    3 ≤ outsidePairs covered := by
  have hc : covered = 0 ∨ covered = 1 := by omega
  rcases hc with rfl | rfl <;> decide

theorem outside_pair_budget_by_type (covered : Nat) (h : covered ≤ 1) :
    outsidePairs covered = 6 - 3 * covered := by
  have hc : covered = 0 ∨ covered = 1 := by omega
  rcases hc with rfl | rfl <;> decide

theorem mixed_pair_budget (covered : Nat) (h : covered ≤ 1) :
    mixedPairs covered = 3 * covered := by
  have hc : covered = 0 ∨ covered = 1 := by omega
  rcases hc with rfl | rfl <;> decide

/-- After disjoint pair charging, a retained density of at least 1/k
forces a quadratic lower bound on the number of outside points. -/
theorem outside_size (m outside edges k : Nat)
    (hdense : m*m ≤ k*edges) (hbudget : 6*edges ≤ outside*outside) :
    6*m*m ≤ k*(outside*outside) := by
  calc
    6*m*m = 6*(m*m) := by grind
    _ ≤ 6*(k*edges) := Nat.mul_le_mul_left 6 hdense
    _ = k*(6*edges) := by grind
    _ ≤ k*(outside*outside) := Nat.mul_le_mul_left k hbudget

end Erdos101FixedDensityCover
