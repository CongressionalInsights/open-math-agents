import Mathlib

namespace CarrierGrid

-- Each vertex is (role, index). The two families of edges are the rows and
-- columns of the array of intersections. The sums use the omitted index.
abbrev Vertex := Fin 3 × Fin 3

def grid : Fin 3 → Fin 3 → Vertex :=
  ![![(0, 0), (2, 2), (1, 1)],
    ![(1, 2), (0, 1), (2, 0)],
    ![(2, 1), (1, 0), (0, 2)]]

theorem nine_distinct : ∀ u v : Fin 3 × Fin 3,
    grid u.1 u.2 = grid v.1 v.2 → u = v := by decide

def isEdge (u v w : Vertex) : Prop :=
  ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    ({u, v, w} : Finset Vertex) = {(0,i), (1,j), (2,k)}

instance (u v w : Vertex) : Decidable (isEdge u v w) := by
  unfold isEdge
  infer_instance

theorem six_off_diagonal_edges : ∀ i : Fin 3,
    isEdge (grid i 0) (grid i 1) (grid i 2) ∧
    isEdge (grid 0 i) (grid 1 i) (grid 2 i) := by decide

section Abelian
variable {G : Type*} [AddCommGroup G]

def sumLabel (x : Fin 3 → G) (k : Fin 3) : G := x 0 + x 1 + x 2 - x k

theorem sumLabel_injective {x : Fin 3 → G} (hx : Function.Injective x) :
    Function.Injective (sumLabel x) := by
  intro i j h
  apply hx
  unfold sumLabel at h
  exact (sub_right_inj.mp h)

theorem all_sums (x : Fin 3 → G) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    x i + x j = sumLabel x k := by
  unfold sumLabel
  apply eq_sub_iff_add_eq.mpr
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | ac_rfl

end Abelian
#print axioms nine_distinct
#print axioms six_off_diagonal_edges
#print axioms sumLabel_injective
#print axioms all_sums
end CarrierGrid
