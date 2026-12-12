import CoverCount
import Cube

/-!
# The twelve edge labels of a cube

Two faces have four pivots in common. The near face uses the four
triples (p,q,r), (p,d,w), (z,b,r), (z,h,w). The far face uses the
same q,d,b,h and replaces (p,r,w,z) by (x,u,v,t).
-/

namespace OrchardRoots.Web
open Motion Finset LatinTable
open scoped Classical
noncomputable section


abbrev Latin := LatinTable P P P
abbrev Triple := P × P × P

structure Diagram where
  p : P
  q : P
  r : P
  d : P
  b : P
  h : P
  w : P
  z : P
  x : P
  u : P
  v : P
  t : P

structure Fits (L : Latin) (a : Diagram) : Prop where
  near₀ : (a.p,a.q,a.r) ∈ L.T
  near₁ : (a.p,a.d,a.w) ∈ L.T
  near₂ : (a.z,a.b,a.r) ∈ L.T
  near₃ : (a.z,a.h,a.w) ∈ L.T
  far₀ : (a.x,a.q,a.u) ∈ L.T
  far₁ : (a.x,a.d,a.v) ∈ L.T
  far₂ : (a.t,a.b,a.u) ∈ L.T
  far₃ : (a.t,a.h,a.v) ∈ L.T

def Diagram.raw (a : Diagram) : Rows P × Cols P :=
  (((a.p,a.z),(a.x,a.t)),((a.q,a.b),(a.d,a.h)))

def Diagram.outer (a : Diagram) := (a.x,a.u,a.v,a.t)
def Diagram.key (a : Diagram) := (a.w,a.z,a.x)
def Diagram.base (a : Diagram) : Triple := (a.p,a.q,a.r)
def Diagram.anchor (a : Diagram) : Triple := (a.z,a.t,a.h)
def Diagram.hit (a : Diagram) : Triple := (a.x,a.q,a.u)
def Diagram.point (a : Diagram) : Fin 8 → P := ![a.p,a.q,a.r,a.d,a.b,a.h,a.w,a.z]

variable {L : Latin} {a c : Diagram}

lemma Fits.raw (g : Fits L a) : a.raw ∈ L.cubes := by
  have m {x y z : P} (h : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub h
  refine mem_filter.mpr ⟨?_,?_,?_⟩
  · simp only [Diagram.raw,rows,mem_product]
    exact ⟨⟨⟨(m g.near₀).1,(m g.near₂).1⟩,(m g.far₀).1,(m g.far₂).1⟩,
      ⟨(m g.near₀).2.1,(m g.near₂).2.1⟩,(m g.near₁).2.1,(m g.near₃).2.1⟩
  · exact ⟨⟨_,(m g.near₀).2.2,g.near₀,g.near₂⟩,_,(m g.far₀).2.2,g.far₀,g.far₂⟩
  exact ⟨⟨_,(m g.near₁).2.2,g.near₁,g.near₃⟩,_,(m g.far₁).2.2,g.far₁,g.far₃⟩

lemma Diagram.ext (g : a.raw = c.raw) (r : a.r = c.r) (w : a.w = c.w)
    (u : a.u = c.u) (v : a.v = c.v) : a = c := by
  cases a
  cases c
  simp only [Diagram.raw,Prod.mk.injEq] at g
  simp only at r w u v
  rcases g with ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  subst_vars
  rfl

lemma Fits.unique (g : Fits L a) (j : Fits L c) (e : a.raw = c.raw) : a = c := by
  have m := e
  simp only [Diagram.raw,Prod.mk.injEq] at m
  rcases m with ⟨⟨⟨p,z⟩,x,t⟩,⟨q,b⟩,d,h⟩
  apply Diagram.ext e
  · exact L.xy _ _ _ _ (p ▸ q ▸ g.near₀) j.near₀
  · exact L.xy _ _ _ _ (p ▸ d ▸ g.near₁) j.near₁
  · exact L.xy _ _ _ _ (x ▸ q ▸ g.far₀) j.far₀
  exact L.xy _ _ _ _ (x ▸ d ▸ g.far₁) j.far₁

lemma Fits.recover (g : Fits L a) (j : Fits L c)
    (p : a.p = c.p) (q : a.q = c.q) (z : a.z = c.z)
    (t : a.t = c.t) (h : a.h = c.h) : a = c := by
  apply g.unique j
  apply L.footprint_injective g.raw j.raw
  simp only [footprint,Diagram.raw,p,q,z,t,h]

lemma Fits.by_outer (g : Fits L a) (j : Fits L c)
    (e : a.outer = c.outer) (p : a.p = c.p) : a = c := by
  simp only [Diagram.outer,Prod.mk.injEq] at e
  obtain ⟨x,u,v,t⟩ := e
  have q : a.q = c.q := L.xz _ _ _ _ (x ▸ u ▸ g.far₀) j.far₀
  have h : a.h = c.h := L.xz _ _ _ _ (t ▸ v ▸ g.far₃) j.far₃
  have b : a.b = c.b := L.xz _ _ _ _ (t ▸ u ▸ g.far₂) j.far₂
  have r : a.r = c.r := L.xy _ _ _ _ (p ▸ q ▸ g.near₀) j.near₀
  exact g.recover j p q (L.yz _ _ _ _ (b ▸ r ▸ g.near₂) j.near₂) t h

lemma Fits.by_key (g : Fits L a) (j : Fits L c)
    (e : a.key = c.key) (p : a.p = c.p) (r : a.r = c.r) : a = c := by
  simp only [Diagram.key,Prod.mk.injEq] at e
  obtain ⟨w,z,x⟩ := e
  have q : a.q = c.q := L.xz _ _ _ _ (p ▸ r ▸ g.near₀) j.near₀
  have b : a.b = c.b := L.xz _ _ _ _ (z ▸ r ▸ g.near₂) j.near₂
  have h : a.h = c.h := L.xz _ _ _ _ (z ▸ w ▸ g.near₃) j.near₃
  have u : a.u = c.u := L.xy _ _ _ _ (x ▸ q ▸ g.far₀) j.far₀
  exact g.recover j p q z (L.yz _ _ _ _ (b ▸ u ▸ g.far₂) j.far₂) h

lemma Fits.move (g : Fits L a) : L.move a.anchor a.base a.hit := by
  have m {x y z : P} (h : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub h
  exact ⟨g.near₀,g.far₀,rfl,⟨_,(m g.near₁).2.1,⟨_,(m g.near₁).2.2,g.near₁,g.near₃⟩,
    _,(m g.far₁).2.2,g.far₁,g.far₃⟩,_,(m g.near₂).2.1,g.near₂,g.far₂⟩

lemma diagrams_of_cubes (L : Latin) :
    ∃ S : Finset Diagram, L.cubes.card ≤ S.card ∧ ∀ a ∈ S, Fits L a := by
  have get : ∀ t ∈ L.cubes, ∃ a : Diagram, a.raw = t ∧ Fits L a := by
    rintro ⟨⟨⟨p,z⟩,x,t⟩,⟨q,b⟩,d,h⟩ e
    obtain ⟨_,f,g⟩ := mem_filter.mp e
    obtain ⟨⟨r,_,a0,a2⟩,u,_,b0,b2⟩ :=
      (show L.link p z q b ∧ L.link x t q b from f)
    obtain ⟨⟨w,_,a1,a3⟩,v,_,b1,b3⟩ :=
      (show L.link p z d h ∧ L.link x t d h from g)
    exact ⟨⟨p,q,r,d,b,h,w,z,x,u,v,t⟩,rfl,⟨a0,a1,a2,a3,b0,b1,b2,b3⟩⟩
  let : Nonempty Diagram := ⟨⟨0,0,0,0,0,0,0,0,0,0,0,0⟩⟩
  choose! f h u using get
  refine ⟨L.cubes.image f,?_,?_⟩
  · exact card_le_card_of_injOn f (fun _ g => mem_image_of_mem _ g)
      (fun _ hx _ hy e => (h _ hx).symm.trans ((congrArg Diagram.raw e).trans (h _ hy)))
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  exact u b hb

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.Fits.recover
#print axioms OrchardRoots.Web.Fits.by_outer
#print axioms OrchardRoots.Web.Fits.by_key
#print axioms OrchardRoots.Web.diagrams_of_cubes
