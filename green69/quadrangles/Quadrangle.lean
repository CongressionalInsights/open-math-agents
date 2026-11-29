import FormalConjectures.GreensOpenProblems.«69»
import Mathlib

/-! A marked complete quadrangle and its opposite-side concurrence test. -/
namespace Green69Quadrangle
open Matrix MvPolynomial
open scoped Matrix Classical

abbrev V := Fin 3 → ℝ
abbrev P := MvPolynomial (Fin 2) ℝ

def marks (t u v r s h : ℝ) : Fin 10 → V :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![1,t,0], ![1,0,u], ![0,1,v],
    ![r,r,1+r], ![s,1+s,s], ![1+h,h,h]]

def cross (a b : V) : V :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def connectors (t u v r s h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := marks t u v r s h
  ![cross (p 4) (p 7), cross (p 5) (p 8), cross (p 6) (p 9)]

def basisValue (t u v : ℝ) (p : V) : V :=
  let x := p 0
  let y := p 1
  let z := p 2
  ![x*y*(t*x-y-(t-1)*z), x*z*(u*x-z-(u-1)*y), y*z*(v*y-z-(v-1)*x)]

def lastRows (t u v r s h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := marks t u v r s h
  ![basisValue t u v (p 7), basisValue t u v (p 8), basisValue t u v (p 9)]

theorem det_identity (t u v r s h : ℝ) :
    (lastRows t u v r s h).det = h*r*s*(connectors t u v r s h).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [lastRows, connectors, marks, basisValue, cross, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The common cubic obtained by a nonzero vector of coefficients. -/
theorem cubic_witness (t u v r s h : ℝ)
    (hcon : ∃ z ≠ 0, (connectors t u v r s h) *ᵥ z = 0) :
    ∃ c : V, c ≠ 0 ∧ ∀ i : Fin 10, (basisValue t u v (marks t u v r s h i)) ⬝ᵥ c = 0 := by
  have hd : (lastRows t u v r s h).det = 0 := by
    rw [det_identity, Matrix.exists_mulVec_eq_zero_iff.mp hcon, mul_zero]
  obtain ⟨c,hc,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨c,hc,?_⟩
  have row (j : Fin 3) := congrFun he j
  intro i
  fin_cases i
  all_goals first
    | exact row 0
    | exact row 1
    | exact row 2
    | simp [basisValue, marks, dotProduct, Fin.sum_univ_three]

def chart (a b d : ℝ) (p : V) := a*p 0+b*p 1+d*p 2

noncomputable def affinePt (a b d : ℝ) (p : V) : ℝ × ℝ := (p 0/chart a b d p,p 1/chart a b d p)

private noncomputable def zCoord (a b d : ℝ) : P :=
  C (1/d)*(1 - C a * X 0 - C b * X 1)

private noncomputable def form (a b d t u v : ℝ) (c : V) : P :=
  let x : P := X 0
  let y : P := X 1
  let z := zCoord a b d
  C (c 0)*x*y*(C t*x-y-C (t-1)*z) +
    C (c 1)*x*z*(C u*x-z-C (u-1)*y) + C (c 2)*y*z*(C v*y-z-C (v-1)*x)

private lemma form_eval (a b d t u v : ℝ) (c p : V) (hd : d ≠ 0) (hn : chart a b d p ≠ 0) :
    let q := affinePt a b d p
    eval ![q.1,q.2] (form a b d t u v c) =
      (basisValue t u v p ⬝ᵥ c) / (chart a b d p)^3 := by
  dsimp only [affinePt]
  have hz : eval ![p 0/chart a b d p,p 1/chart a b d p] (zCoord a b d) =
      p 2 / chart a b d p := by
    simp [zCoord]
    field_simp
    dsimp [chart]
    ring
  simp only [form, map_add, map_mul, map_sub, eval_C, eval_X, hz, Matrix.cons_val_zero,
    Matrix.cons_val_one, basisValue, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]
  simp only [Matrix.head_cons, Matrix.tail_cons]
  field_simp

private lemma form_degree (a b d t u v : ℝ) (c : V) :
    (form a b d t u v c).totalDegree ≤ 3 := by
  have plus {f g : P} {m : ℕ} (hf : f.totalDegree ≤ m) (hg : g.totalDegree ≤ m) :
      (f+g).totalDegree ≤ m := (totalDegree_add _ _).trans (max_le hf hg)
  have minus {f g : P} {m : ℕ} (hf : f.totalDegree ≤ m) (hg : g.totalDegree ≤ m) :
      (f-g).totalDegree ≤ m := (totalDegree_sub _ _).trans (max_le hf hg)
  have times {f g : P} {i j : ℕ} (hf : f.totalDegree ≤ i) (hg : g.totalDegree ≤ j) :
      (f*g).totalDegree ≤ i+j := (totalDegree_mul _ _).trans (Nat.add_le_add hf hg)
  have scale (k : ℝ) {f : P} {m : ℕ} (hf : f.totalDegree ≤ m) :
      (C k*f).totalDegree ≤ m := by
    exact (totalDegree_mul _ _).trans (by simpa using hf)
  have hx (i : Fin 2) : (X i : P).totalDegree ≤ 1 := by simp
  have hz : (zCoord a b d).totalDegree ≤ 1 := scale _ (minus (minus (by simp) (scale _ (hx 0))) (scale _ (hx 1)))
  exact plus (plus (times (times (scale _ (hx 0)) (hx 1)) (minus (minus (scale _ (hx 0)) (hx 1)) (scale _ hz)))
    (times (times (scale _ (hx 0)) hz) (minus (minus (scale _ (hx 0)) hz) (scale _ (hx 1)))))
    (times (times (scale _ (hx 1)) hz) (minus (minus (scale _ (hx 1)) hz) (scale _ (hx 0))))

private lemma probe (a b t : ℝ) (hb : b ≠ 0) : ∃ w : ℝ, w ≠ 0 ∧ w ≠ t ∧ a+b*w ≠ 0 := by
  obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset ({0,t,-a/b} : Finset ℝ)
  simp at hw
  refine ⟨w,hw.1,hw.2.1,?_⟩
  intro h
  apply hw.2.2
  apply (eq_div_iff hb).mpr
  linarith only [h, mul_comm w b]

/-- In any affine chart containing the frame vertices and the six side marks,
concurrence of the three opposite-side connectors gives Green's actual OnCubic. -/
theorem onCubic_of_concurrent (a b d t u v r s h : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)
    (hchart : ∀ i, chart a b d (marks t u v r s h i) ≠ 0)
    (hcon : ∃ z ≠ 0, (connectors t u v r s h) *ᵥ z = 0) :
    Green69.OnCubic (Finset.univ.image (fun i => affinePt a b d (marks t u v r s h i))) := by
  obtain ⟨c,hc,hc0⟩ := cubic_witness t u v r s h hcon
  refine ⟨form a b d t u v c,?_,form_degree ..,?_⟩
  · intro hzero
    have van (p : V) (hp : chart a b d p ≠ 0) : basisValue t u v p ⬝ᵥ c = 0 := by
      have ev := form_eval a b d t u v c p hd hp
      dsimp only at ev
      rw [hzero,map_zero] at ev
      exact (div_eq_zero_iff.mp ev.symm).resolve_right (pow_ne_zero _ hp)
    obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! h
      exact hc (funext h)
    fin_cases i
    · obtain ⟨w,hw,hwt,hch⟩ := probe a b t hb
      have H := van ![1,w,0] (by simpa [chart] using hch)
      simp [basisValue,dotProduct,Fin.sum_univ_three,hw,sub_ne_zero.mpr hwt.symm] at H
      exact hi H
    · obtain ⟨w,hw,hwu,hch⟩ := probe a d u hd
      have H := van ![1,0,w] (by simpa [chart] using hch)
      simp [basisValue,dotProduct,Fin.sum_univ_three,hw,sub_ne_zero.mpr hwu.symm] at H
      exact hi H
    · obtain ⟨w,hw,hwv,hch⟩ := probe b d v hd
      have H := van ![0,1,w] (by simpa [chart] using hch)
      simp [basisValue,dotProduct,Fin.sum_univ_three,hw,sub_ne_zero.mpr hwv.symm] at H
      exact hi H
  · intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    rw [form_eval a b d t u v c _ hd (hchart i),hc0 i,zero_div]

/-- The exact ten-point conclusion for an ambient marked set containing the
ten distinct affine marks of such a quadrangle. -/
theorem ten_of_concurrent (A : Finset (ℝ × ℝ)) (a b d t u v r s h : ℝ)
    (hb : b ≠ 0) (hd : d ≠ 0) (hchart : ∀ i, chart a b d (marks t u v r s h i) ≠ 0)
    (hinj : Function.Injective (fun i => affinePt a b d (marks t u v r s h i)))
    (hA : ∀ i, affinePt a b d (marks t u v r s h i) ∈ A)
    (hcon : ∃ z ≠ 0, (connectors t u v r s h) *ᵥ z = 0) :
    ∃ S ⊆ A, S.card = 10 ∧ Green69.OnCubic S := by
  refine ⟨_, ?_, ?_, onCubic_of_concurrent a b d t u v r s h hb hd hchart hcon⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hA i
  · rw [Finset.card_image_of_injective _ hinj]
    simp

#print axioms ten_of_concurrent
#print axioms det_identity
#print axioms onCubic_of_concurrent
end Green69Quadrangle
