import DegreeOne
import Linearization

/-!
# Degree two polynomials from two motions
-/

namespace OrchardRoots.Motion
open MvPolynomial
noncomputable section

variable {ι : Type}

def offset (a u : P) := aff (wedge a u) (-u.2) u.1

lemma offset_eval (a u y : P) : value (offset a u) y = wedge (a-y) u := by
  rw [offset,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

def quad (x u v : ι → P) (i j : ι) : Curve :=
  offset (x i) (u i) * offset (x j) (v j) - offset (x i) (v i) * offset (x j) (u j)

lemma quad_degree (x u v : ι → P) (i j : ι) :
    (quad x u v i j).totalDegree ≤ 2 := by
  have h (a b : P) : (offset a b).totalDegree ≤ 1 := aff_deg ..
  refine (totalDegree_sub ..).trans (max_le ?_ ?_) <;>
    exact (totalDegree_mul ..).trans (Nat.add_le_add (h ..) (h ..))

lemma quad_eval (x u v : ι → P) (i j : ι) (y : P) :
    value (quad x u v i j) y = wedge (ray x u v y i) (ray x u v y j) := by
  have r (a b : P) : eval (atPt y) (offset a b) = wedge (a-y) b := offset_eval ..
  unfold value quad
  simp only [map_sub,map_mul,r]
  rfl

lemma quad_flip (x u v : ι → P) (i j : ι) : quad x u v j i = - quad x u v i j := by
  unfold quad
  ring

lemma quad_zero_left (x u v : ι → P) (i j : ι) : value (quad x u v i j) (x i) = 0 := by
  rw [quad_eval]
  simp [ray,wedge]

lemma quad_zero_right (x u v : ι → P) (i j : ι) : value (quad x u v i j) (x j) = 0 := by
  rw [quad_eval]
  simp [ray,wedge]

/-- If the first mark can move along each coordinate axis, a second
mark whose determinant with it vanishes identically is stationary. -/
lemma frozen {x u v : ι → P} {i j : ι} (h : x i ≠ x j)
    (du : u i = (1,0)) (dv : v i = (0,1)) (zero : quad x u v i j = 0) :
    u j = 0 ∧ v j = 0 := by
  let a := x j - x i
  have e (w : P) : w.1 * wedge (a+w) (u j) + w.2 * wedge (a+w) (v j) = 0 := by
    have g := quad_eval x u v i j (x i-w)
    rw [zero,show value 0 (x i-w) = 0 by simp [value]] at g
    unfold ray at g
    rw [du,dv,sub_sub_cancel,show x j - (x i-w) = a+w by unfold a; abel] at g
    simp only [wedge, mul_one, mul_zero, sub_zero, zero_sub] at g ⊢
    linear_combination g
  have e1 := e (1,0)
  have e2 := e (-1,0)
  have e3 := e (0,1)
  have e4 := e (0,-1)
  have e5 := e (1,1)
  simp only [wedge,Prod.fst_add,Prod.snd_add] at e1 e2 e3 e4 e5
  have h1 : (u j).2 = 0 := by linarith
  have h2 : (v j).1 = 0 := by linarith
  have h3 : (u j).1 = (v j).2 := by linarith
  rw [h1] at e1
  rw [h2] at e3
  have h4 : a.2*(u j).1 = 0 := by linarith
  have h5 : a.1*(v j).2 = 0 := by linarith
  have h6 : (u j).1 = 0 := by
    by_contra nz
    rw [← h3] at h5
    apply h
    exact (sub_eq_zero.mp (show x j - x i = 0 from Prod.ext
      ((mul_eq_zero.mp h5).resolve_right nz) ((mul_eq_zero.mp h4).resolve_right nz))).symm
  exact ⟨Prod.ext h6 h1,Prod.ext h2 (h3.symm.trans h6)⟩

/-- A concrete cell at a marked pivot. -/
structure Cell (x z : ι → P) (y : P) (s : ι → ℝ) : Prop where
  on : AtPivot x z y s
  nz : ∀ i, s i ≠ 0
  nt : ∀ i, 1-s i ≠ 0
  sep : ∀ i j, i ≠ j → wedge (x i-y) (x j-y) ≠ 0

variable {x z u v : ι → P} {y : P} {s : ι → ℝ}

lemma Cell.distinct (o : Cell x z y s) : Function.Injective x := by
  intro i j h
  by_contra ne
  exact o.sep i j ne (by rw [h,self_wedge])

lemma Cell.apart (o : Cell x z y s) {i j : ι} (h : i ≠ j) : x i ≠ y := by
  intro b
  exact o.sep i j h (by rw [b,sub_self]; simp [wedge])

lemma nontrivial_quad (o : Cell x z y s) (a : admissible x z u) (b : admissible x z v)
    (i j k : ι) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (du : u i = (1,0)) (dv : v i = (0,1)) :
    quad x u v i j ≠ 0 ∨ quad x u v i k ≠ 0 := by
  by_contra! e
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv e.1
  obtain ⟨ku,kv⟩ := frozen (o.distinct.ne ik) du dv e.2
  have g (d : ι → P) (ad : admissible x z d) (j0 : d j = 0) (k0 : d k = 0) :
      wedge (x i-y) (d i) = 0 := by
    have r := derivative o.on ad i j k
    have e0 (w : P) : wedge w 0 = 0 := by simp [wedge]
    simp only [linearTerm,j0,k0,e0,mul_zero,zero_mul,add_zero] at r
    exact (mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (o.sep j k jk))).resolve_left (o.nz i)
  have e1 := g u a ju ku
  have e2 := g v b jv kv
  rw [du] at e1
  rw [dv] at e2
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at e1 e2
  exact o.apart ij (sub_eq_zero.mp (Prod.ext e2 e1))

end
end OrchardRoots.Motion
