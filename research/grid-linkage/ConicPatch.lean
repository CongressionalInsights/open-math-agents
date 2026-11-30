import ConicChart
import PatchGridAdapter

namespace ConicPatch
open CubicProjectiveGrid CubicExchange AffinePatchClosure PatchGridAdapter
open scoped Matrix

private abbrev Coeff := Fin 10 → ℝ

private def cubic (a : Coeff) : Form :=
  ⟨a 0, ⟨a 1,a 2,a 3⟩, ⟨a 4,a 5,a 6⟩, ⟨a 7,a 8,a 9⟩⟩

private noncomputable def evaluation (p : V) : Coeff →ₗ[ℝ] ℝ where
  toFun a := eval (cubic a) (triple p)
  map_add' a b := by simp [cubic,eval,binary,linear,triple]; ring
  map_smul' t a := by simp [cubic,eval,binary,linear,triple]; ring

/-- Ten evaluations at fixed affine points detect every coefficient. -/
private theorem detects (a : Coeff) (vanish : ∀ p, evaluation p a = 0) : a = 0 := by
  have grid (x y : ℝ) := vanish ![x,y,1]
  simp [evaluation,cubic,eval,binary,linear,triple] at grid
  have h0 := grid 0 0
  have h1 := grid 1 0
  have h2 := grid (-1) 0
  have h3 := grid 2 0
  have h4 := grid 0 1
  have h5 := grid 0 (-1)
  have h6 := grid 0 2
  have h7 := grid 1 1
  have h8 := grid 1 (-1)
  have h9 := grid (-1) 1
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  ext i
  fin_cases i
  · change a 0 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 1 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 2 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 3 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 4 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 5 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 6 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 7 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 8 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  · change a 9 = 0
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

theorem nine_point_cubic (p : Fin 9 → V) :
    ∃ h : Form, (∃ v, eval h (triple v) ≠ 0) ∧ ∀ i, eval h (triple (p i)) = 0 := by
  classical
  let T := LinearMap.pi (fun i => evaluation (p i))
  have hn : ¬ Function.Injective T := by
    intro inj
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    norm_num [Coeff] at dim
  obtain ⟨a,ha,hnz⟩ : ∃ a : Coeff, T a = 0 ∧ a ≠ 0 := by
    by_contra! allZero
    exact hn (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr allZero))
  refine ⟨cubic a, ?_, fun i => congrFun ha i⟩
  by_contra! allZero
  exact hnz (detects a allZero)

private def seedMark : Fin 9 → Mark :=
  ![.a 0,.a 1,.a 2,.a 3,.b 0,.b 1,.b 2,.c 1,.c 2]

def offMark : Fin 5 → Mark := ![.b 0,.b 1,.b 2,.c 1,.c 2]

/-- The actual indexed patch cannot occur on a nonsingular real conic when
these five off-conic seeds obey the four-point line cap. -/
theorem impossible (P : Mark → V) (L : Cell → Line) (g : Geometry P L)
    (B : ConicChart.Pairing) (sym : ∀ x y, B x y = B y x) (nd : B.Nondegenerate)
    (anchorsOn : ∀ i, B (P (.a i)) (P (.a i)) = 0)
    (off : ∀ i, B (P (offMark i)) (P (offMark i)) ≠ 0)
    (cap : ∀ l : Line, (∀ i, l (P (offMark i)) = 0) → l = 0) : False := by
  classical
  obtain ⟨h,⟨v,hv⟩,seedEq⟩ := nine_point_cubic (P ∘ seedMark)
  have isSeed : ∀ m ∈ seeds, ∃ i, seedMark i = m := by decide
  have seed (m) (hm : m ∈ seeds) : eval h (triple (P m)) = 0 := by
    obtain ⟨i,rfl⟩ := isSeed m hm
    exact seedEq i
  have allA (i : Fin 7) : eval h (triple (P (.a i))) = 0 :=
    geometric_seven_anchors h P L g seed _ ((by decide : ∀ j : Fin 7, Mark.a j ∈ anchors) i)
  have ap (i j : Fin 7) (ne : i ≠ j) (k : ℝ) : P (.a i) ≠ k • P (.a j) := by
    intro eq
    have hi := g.points (.a i) (.a j) (by simpa using ne)
    have bad := LinearIndependent.pair_iff.mp hi 1 (-k) (by rw [eq]; module)
    exact one_ne_zero bad.1
  have hn : P (.a 0) ≠ 0 := by
    simpa using ap 0 1 (by decide) 0
  obtain ⟨l,hl⟩ := ConicChart.seven_anchor_factor B sym nd (fun i => P (.a i))
    hn ap anchorsOn h allA
  have zero := cap l (fun i => (mul_eq_zero.mp ((hl _).symm.trans
    (seed _ ((by decide : ∀ j : Fin 5, offMark j ∈ seeds) i)))).resolve_left (off i))
  exact hv (by rw [hl,zero]; simp)

end ConicPatch
