import Abel

/-!
# Differentials of three collinear points with chosen normals
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A point and the two components of its normal. -/
abbrev Mark (F : Type*) := (F × F) × (F × F)

def area (p q r : Mark L) :=
  (p.1.1-q.1.1)*(r.1.2-q.1.2) - (p.1.2-q.1.2)*(r.1.1-q.1.1)

def pitch (p q r : Mark L) :=
  p.2.1*(r.1.1-q.1.1) + p.2.2*(r.1.2-q.1.2)

structure Join (p q r : Mark L) : Prop where
  inc : area p q r = 0
  pq : p.1.1 ≠ q.1.1
  pr : p.1.1 ≠ r.1.1
  qr : q.1.1 ≠ r.1.1
  left : pitch p q r ≠ 0
  center : pitch q p r ≠ 0
  right : pitch r q p ≠ 0

def Rest (H : Derivation K L L) (p : Mark L) :=
  H p.1.1 = 0 ∧ H p.1.2 = 0

def Quiet (H : Derivation K L L) (p : Mark L) :=
  Rest H p ∧ H p.2.1 = 0 ∧ H p.2.2 = 0

structure Guided (K : Type*) [Field K] [Algebra K L] (p : Mark L) : Prop where
  normal : ∀ H : Derivation K L L, p.2.1 * H p.1.1 + p.2.2 * H p.1.2 = 0
  still : ∀ H : Derivation K L L, Rest H p → Quiet H p

structure Speed (H : Derivation K L L) (p : Mark L) (s : L) : Prop where
  fst : H p.1.1 = -p.2.2 * s
  snd : H p.1.2 = p.2.1 * s

variable {p q r : Mark L} {H : Derivation K L L} {s t : L}

lemma Join.flip (j : Join p q r) : Join r q p := by
  refine ⟨?_,Ne.symm j.qr,Ne.symm j.pr,Ne.symm j.pq,j.right,?_,j.left⟩
  · have := j.inc
    unfold area at *
    linear_combination -this
  intro e
  apply j.center
  unfold pitch at *
  linear_combination -e

lemma Guided.speed (g : Guided K p) (j : Join p q r) (H : Derivation K L L) :
    ∃ s, Speed H p s := by
  have e := g.normal H
  by_cases h : p.2.1 = 0
  · have z : p.2.2 ≠ 0 := by
      intro b
      apply j.left
      simp [pitch,h,b]
    rw [h,zero_mul,zero_add] at e
    refine ⟨-H p.1.1/p.2.2,?_,?_⟩
    · field_simp
    · rw [h,zero_mul]
      exact (mul_eq_zero.mp e).resolve_left z
  refine ⟨H p.1.2/p.2.1,?_,?_⟩
  · field_simp
    linear_combination e
  field_simp

def Match (p q r : Mark L) (s t : L) :=
  pitch p q r * s = pitch r q p * t

lemma Join.speeds (j : Join p q r) (l : Speed H p s) (m : Rest H q)
    (n : Speed H r t) : Match p q r s t := by
  have e := congrArg H j.inc
  simp only [area,map_sub,leibniz,smul_eq_mul,l.fst,l.snd,m.1,m.2,n.fst,n.snd,map_zero] at e
  unfold Match pitch
  linear_combination -e

lemma Join.pivot_rest (j : Join p q r) (g : Guided K q)
    (hp : Rest H p) (hr : Rest H r) : Rest H q := by
  have e := congrArg H j.inc
  simp only [area,map_sub,leibniz,smul_eq_mul,hp.1,hp.2,hr.1,hr.2,map_zero] at e
  have a := g.normal H
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left j.center
    unfold pitch
    linear_combination (r.1.1-p.1.1)*a - q.2.2*e
  refine (mul_eq_zero.mp ?_).resolve_left j.center
  unfold pitch
  linear_combination (r.1.2-p.1.2)*a + q.2.1*e

lemma Match.rest (e : Match p q r s t) (j : Join p q r)
    (a : Quiet H p) (b : Rest H q) (c : Quiet H r) (h : H t = 0) : H s = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left j.left
  have w := congrArg H e
  simp only [pitch,leibniz,map_add,map_sub,smul_eq_mul,a.1.1,a.1.2,a.2.1,a.2.2,
    b.1,b.2,c.1.1,c.1.2,c.2.1,c.2.2,h] at w
  unfold pitch
  linear_combination w

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.Join.speeds
#print axioms OrchardRoots.Web.Join.pivot_rest
