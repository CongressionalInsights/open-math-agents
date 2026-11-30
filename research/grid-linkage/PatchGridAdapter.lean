import CubicProjectiveGrid
import AffinePatchClosure

namespace PatchGridAdapter

open AffinePatchClosure CubicProjectiveGrid CubicExchange

abbrev Cell := Nat × Nat
abbrev Line := CubicProjectiveGrid.V →ₗ[ℝ] ℝ

def rowCell (s : Step) (i : Fin 3) : Cell := (s.u+i.val,s.v+(i.val+1)%3)
def colCell (s : Step) (j : Fin 3) : Cell := (s.u+j.val,s.v+(j.val+2)%3)
def indices : List (Fin 3) := [0,1,2]
def cells := steps.flatMap fun s => indices.map (rowCell s) ++ indices.map (colCell s)
def labels (e : Cell) : List Mark :=
  [.a (Fin.ofNat 7 e.1), .b (Fin.ofNat 5 e.2), .c (Fin.ofNat 8 (e.1+e.2))]

def meet (s : Step) (i j : Fin 3) : Mark :=
  let r := rowCell s i
  let c := colCell s j
  if r.1 = c.1 then .a (Fin.ofNat 7 r.1)
  else if r.2 = c.2 then .b (Fin.ofNat 5 r.2)
  else .c (Fin.ofNat 8 (r.1+r.2))

/-- Finite placement conditions for a step; these assert no cubic conclusion. -/
def Indexed (s : Step) : Prop := ∃ u v : Fin 3,
    let R := fun i => rowCell s (i+u)
    let C := fun j => colCell s (j+v)
    let M := fun i j => meet s (i+u) (j+v)
    M 2 2 = s.next ∧
    (∀ i j, R i ∈ cells ∧ C j ∈ cells ∧ R i ≠ C j ∧
      M i j ∈ labels (R i) ∧ M i j ∈ labels (C j) ∧ M i j ∈ grid s) ∧
    (∀ i j k l, (i,j) ≠ (k,l) → M i j ≠ M k l)

private theorem index_c3 : Indexed ⟨0,0,.c 3⟩ :=
  ⟨2, 0, by decide +kernel⟩

private theorem index_c4 : Indexed ⟨1,0,.c 4⟩ :=
  ⟨2, 0, by decide +kernel⟩

private theorem index_b3 : Indexed ⟨0,1,.b 3⟩ :=
  ⟨2, 1, by decide +kernel⟩

private theorem index_c5 : Indexed ⟨1,1,.c 5⟩ :=
  ⟨2, 0, by decide +kernel⟩

private theorem index_a4 : Indexed ⟨2,0,.a 4⟩ :=
  ⟨0, 0, by decide +kernel⟩

private theorem index_b4 : Indexed ⟨0,2,.b 4⟩ :=
  ⟨2, 1, by decide +kernel⟩

private theorem index_c6 : Indexed ⟨2,1,.c 6⟩ :=
  ⟨2, 0, by decide +kernel⟩

private theorem index_a5 : Indexed ⟨3,0,.a 5⟩ :=
  ⟨0, 0, by decide +kernel⟩

private theorem index_c7 : Indexed ⟨2,2,.c 7⟩ :=
  ⟨2, 0, by decide +kernel⟩

private theorem index_a6 : Indexed ⟨4,0,.a 6⟩ :=
  ⟨0, 0, by decide +kernel⟩

theorem all_indexed : ∀ s ∈ steps, Indexed s := by
  intro s hs
  simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact index_c3
  · exact index_c4
  · exact index_b3
  · exact index_c5
  · exact index_a4
  · exact index_b4
  · exact index_c6
  · exact index_a5
  · exact index_c7
  · exact index_a6

/-- Geometry of the specified carriers; no cubic closure assumption. -/
structure Geometry (P : Mark → CubicProjectiveGrid.V) (L : Cell → Line) : Prop where
  proper : ∀ e ∈ cells, L e ≠ 0
  distinct : ∀ e ∈ cells, ∀ f ∈ cells, e ≠ f → (L e).ker ≠ (L f).ker
  incident : ∀ e ∈ cells, ∀ m ∈ labels e, L e (P m) = 0
  points : ∀ m n, m ≠ n → LinearIndependent ℝ ![P m,P n]

theorem grid_exchange (h : Form) (P : Mark → CubicProjectiveGrid.V) (L : Cell → Line)
    (g : Geometry P L) (s : Step) (layout : Indexed s)
    (known : ∀ m ∈ grid s, m ≠ s.next → eval h (triple (P m)) = 0) :
    eval h (triple (P s.next)) = 0 := by
  obtain ⟨u,v,last,hits,inj⟩ := layout
  let M := fun i j => meet s (i+u) (j+v)
  change M 2 2 = s.next at last
  rw [← last]
  apply projective_ninth h (fun i => L (rowCell s (i+u))) (fun j => L (colCell s (j+v)))
    (fun i j => P (M i j))
  · exact fun i => g.proper _ (hits i 0).1
  · exact fun j => g.proper _ (hits 0 j).2.1
  · exact fun i j => g.distinct _ (hits i j).1 _ (hits i j).2.1 (hits i j).2.2.1
  · exact fun i j => g.incident _ (hits i j).1 _ (hits i j).2.2.2.1
  · exact fun i j => g.incident _ (hits i j).2.1 _ (hits i j).2.2.2.2.1
  · exact fun i j k l ne => g.points _ _ (inj i j k l ne)
  · intro i j ne
    apply known _ (hits i j).2.2.2.2.2
    rw [← last]
    exact inj i j 2 2 ne

theorem geometric_seven_anchors (h : Form) (P : Mark → CubicProjectiveGrid.V)
    (L : Cell → Line) (g : Geometry P L)
    (seed : ∀ m ∈ seeds, eval h (triple (P m)) = 0) :
    ∀ m ∈ anchors, eval h (triple (P m)) = 0 :=
  seven_anchors _ seed (fun s hs => grid_exchange h P L g s (all_indexed s hs))

end PatchGridAdapter
