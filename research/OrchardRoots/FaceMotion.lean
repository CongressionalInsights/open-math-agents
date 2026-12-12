import Guide

/-!
# Tangent transport around one four-sided face
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

structure Face (p q r d b h w z : Mark L) : Prop where
  base : Join p q r
  west : Join p d w
  east : Join r b z
  far : Join w h z

def balanced (p q r d b h w z : Mark L) :=
  pitch p q r * pitch w d p * pitch z h w * pitch r b z =
  pitch r q p * pitch z b r * pitch p d w * pitch w h z

variable {p q r d b h w z : Mark L}

lemma cycle_rule {A B C D E F G H s t i j : L}
    (ns : s ≠ 0) (a : A*s=B*t) (c : C*s=D*i) (e : E*t=F*j) (g : G*i=H*j) :
    A*D*H*E = B*F*C*G := by
  apply mul_left_cancel₀ ns
  linear_combination D*H*E*a - B*F*G*c + B*D*H*e - B*D*F*g

lemma Face.motion (o : Face p q r d b h w z) (gp : Guided K p) (gr : Guided K r)
    (gw : Guided K w) (gz : Guided K z) (H : Derivation K L L) (n : H p.1.1 ≠ 0)
    (hq : Rest H q) (hd : Rest H d) (hb : Rest H b) (hh : Rest H h) :
    balanced p q r d b h w z := by
  obtain ⟨s,hs⟩ := gp.speed o.base H
  obtain ⟨t,ht⟩ := gr.speed o.east H
  obtain ⟨i,hi⟩ := gw.speed o.far H
  obtain ⟨j,hj⟩ := gz.speed o.far.flip H
  have ns : s ≠ 0 := fun e => n (by rw [hs.fst,e,mul_zero])
  exact cycle_rule ns (o.base.speeds hs hq ht) (o.west.speeds hs hd hi)
    (o.east.speeds ht hb hj) (o.far.speeds hi hh hj)

def step (p q r : Mark L) := pitch r q p / pitch p q r

lemma Face.tip (o : Face p q r d b h w z) (e : balanced p q r d b h w z) :
    Corner p q r d b w z (step p d w * step w h z) (step r b z) (step w h z) 1 := by
  have c := o.west.left
  have a := o.west.right
  have g := o.east.left
  have f := o.east.right
  have i := o.far.left
  have j := o.far.right
  refine ⟨o.base,o.west,o.east,mul_ne_zero (div_ne_zero a c) (div_ne_zero j i),
    div_ne_zero f g,?_,?_,?_⟩
  · unfold Match step
    unfold balanced at e
    field_simp
    linear_combination e
  · unfold Match step
    rw [← mul_assoc,mul_div_cancel₀ _ c]
  unfold Match step
  rw [mul_div_cancel₀ _ g,mul_one]

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.Face.motion
#print axioms OrchardRoots.Web.Face.tip
