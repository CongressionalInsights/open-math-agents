import RankLocus
import Prepared

/-!
# Three positions along each of two lines
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}

structure Axis where
  base : P
  dir : P
  time : ℝ

structure Pencil where
  head : P
  scale : ℝ

def Pencil.atPt (g : Pencil) (p : P) := g.head - g.scale • p

def Pencil.nonzero (g : Pencil) := g.head ≠ 0 ∨ g.scale ≠ 0

def Axis.good (a : Axis) := a.dir ≠ 0 ∧ a.time ≠ 0 ∧ a.time ≠ 1

def Axis.row (a : Axis) : Fin 3 → P :=
  ![a.base, a.base + a.dir, a.base + a.time • a.dir]

def Axis.through (a : Axis) (p : P) := ∃ h : ℝ, p = a.base + h • a.dir

def Pencil.carries (g : Pencil) (a : Axis) := wedge (g.atPt a.base) a.dir = 0

def meet (a b : Axis) : ℝ :=
  let R := wedge (a.base-b.base) b.dir
  let S := wedge (a.base-b.base) a.dir
  let T := wedge a.dir b.dir
  (b.time-a.time)*R*S + a.time*(b.time-1)*T*S + b.time*(1-a.time)*T*R

lemma trio_meet (a b : Axis) : trio a.row b.row 0 1 2 = meet a b := by
  change wedge a.base b.base *
    wedge ((a.base+a.dir)-(b.base+b.dir))
      ((a.base+a.time • a.dir)-(b.base+b.time • b.dir)) +
    wedge (a.base+a.dir) (b.base+b.dir) *
      wedge ((a.base+a.time • a.dir)-(b.base+b.time • b.dir)) (a.base-b.base) +
    wedge (a.base+a.time • a.dir) (b.base+b.time • b.dir) *
      wedge (a.base-b.base) ((a.base+a.dir)-(b.base+b.dir)) = _
  simp only [meet,wedge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

lemma meet_on (b : Axis) (h t : ℝ) (v : P) :
    meet ⟨b.base + h • b.dir,v,t⟩ b = h*(1-b.time)*t*(wedge v b.dir)^2 := by
  simp only [meet,wedge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

lemma meet_swap (a b : Axis) : meet b a = -meet a b := by
  simp only [meet,wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma pencil_along (g : Pencil) (p v : P) (h : ℝ) :
    wedge (g.atPt (p + h • v)) v = wedge (g.atPt p) v := by
  simp only [Pencil.atPt,wedge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma meet_pencil (b : Axis) (g : Pencil) (h t : ℝ) :
    meet ⟨b.base + h • b.dir,g.atPt (b.base + h • b.dir),t⟩ b =
      h*(1-b.time)*t*(wedge (g.atPt b.base) b.dir)^2 := by
  rw [meet_on,pencil_along]

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.trio_meet
#print axioms OrchardRoots.Track.meet_pencil
