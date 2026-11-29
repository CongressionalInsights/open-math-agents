import Mathlib

namespace GridCore

abbrev Cell := Fin 3 × Fin 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Any nonempty missing set of at most three positions has a row or column
with just one missing position. This is the peeling step on a 3-by-3 grid. -/
theorem small_missing_has_leaf : ∀ S : Finset Cell, S.Nonempty → S.card ≤ 3 →
    ∃ i : Fin 3, (S.filter (fun p => p.1 = i)).card = 1 ∨
      (S.filter (fun p => p.2 = i)).card = 1 := by decide

#print axioms small_missing_has_leaf
end GridCore
