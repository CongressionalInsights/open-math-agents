import Mathlib

namespace CubicExchange

variable {K : Type*} [Field K]

structure Triple (K : Type*) where
  x : K
  y : K
  z : K

structure Roots (K : Type*) extends Triple K where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

/-- Every binary cubic, in coordinates with the three specified roots finite.
Its value at the chart's infinity [0:1] is m. -/
def binary (m : K) (b : Triple K) (u v : K) : K :=
  m*v^3 + b.x*u*v^2 + b.y*u^2*v + b.z*u^3

def vanishes (m : K) (b : Triple K) (r : Roots K) : Prop :=
  binary m b 1 r.x = 0 ∧ binary m b 1 r.y = 0 ∧ binary m b 1 r.z = 0

theorem binary_three_roots (m : K) (b : Triple K) (r : Roots K)
    (h : vanishes m b r) (u v : K) :
    binary m b u v = m*(v-r.x*u)*(v-r.y*u)*(v-r.z*u) := by
  obtain ⟨hx, hy, hz⟩ := h
  simp only [binary, one_pow, mul_one] at hx hy hz
  have diff (w : K) (hw : w ≠ r.x)
      (hval : m*w^3+b.x*w^2+b.y*w+b.z = 0) :
      m*(w^2+w*r.x+r.x^2)+b.x*(w+r.x)+b.y = 0 := by
    apply (mul_eq_zero.mp (show (w-r.x)*
      (m*(w^2+w*r.x+r.x^2)+b.x*(w+r.x)+b.y) = 0 by
        linear_combination hval - hx)).resolve_left (sub_ne_zero.mpr hw)
  have hxy := diff r.y r.xy.symm hy
  have hxz := diff r.z r.xz.symm hz
  have hb : m*(r.z+r.y+r.x)+b.x = 0 := by
    apply (mul_eq_zero.mp (show (r.z-r.y)*(m*(r.z+r.y+r.x)+b.x) = 0 by
      linear_combination hxz - hxy)).resolve_left (sub_ne_zero.mpr r.yz.symm)
  unfold binary
  linear_combination u^3*hx + (u^2*(v-r.x*u))*hxy +
    (u*(v-r.x*u)*(v-r.y*u))*hb

/-- All ten coefficients of a ternary cubic: one shared leading coefficient,
three further coefficients per axis row, and three mixed coefficients. -/
structure Cubic (K : Type*) where
  lead : K
  xRow : Triple K
  yRow : Triple K
  mixed : Triple K

def linear (l p : Triple K) : K := l.x*p.x + l.y*p.y + l.z*p.z

def eval (f : Cubic K) (p : Triple K) : K :=
  binary f.lead f.xRow p.x p.z + binary f.lead f.yRow p.y p.z -
    f.lead*p.z^3 + p.x*p.y*linear f.mixed p

def twoRows (f : Cubic K) (r s : Roots K) : Prop :=
  vanishes f.lead f.xRow r ∧ vanishes f.lead f.yRow s

/-- On both complete rows the scalar is the ratio at their intersection
[0:0:1]. Subtracting that multiple leaves the product of the two row
equations and one explicit linear form. -/
theorem glue_rows (h g : Cubic K) (r s : Roots K) (hh : twoRows h r s)
    (hg : twoRows g r s) (hn : g.lead ≠ 0) (p : Triple K) :
    eval h p - (h.lead/g.lead)*eval g p =
    p.x*p.y*(linear h.mixed p - (h.lead/g.lead)*linear g.mixed p) := by
  unfold eval
  rw [binary_three_roots _ _ _ hh.1, binary_three_roots _ _ _ hh.2,
      binary_three_roots _ _ _ hg.1, binary_three_roots _ _ _ hg.2]
  field_simp [hn]
  <;> ring

def combination (a b : K) (p q : Triple K) : Triple K :=
  ⟨a*p.x+b*q.x, a*p.y+b*q.y, a*p.z+b*q.z⟩

/-- The ninth point in normalized homogeneous coordinates. g is any comparison
cubic through the grid (in the six-line application, the column product).
The last row is the projective line spanned by p and q. -/
theorem ninth_point (h g : Cubic K) (r s : Roots K) (hh : twoRows h r s)
    (hg : twoRows g r s) (hn : g.lead ≠ 0)
    (p q : Triple K) (a b : K)
    (hp : p.x*p.y ≠ 0) (hq : q.x*q.y ≠ 0)
    (hp₀ : eval h p = 0) (hq₀ : eval h q = 0)
    (gp : eval g p = 0) (gq : eval g q = 0)
    (gw : eval g (combination a b p q) = 0) :
    eval h (combination a b p q) = 0 := by
  have residual (v : Triple K) (hv : v.x*v.y ≠ 0)
      (h₀ : eval h v = 0) (g₀ : eval g v = 0) :
      linear h.mixed v - (h.lead/g.lead)*linear g.mixed v = 0 := by
    have eq := glue_rows h g r s hh hg hn v
    rw [h₀, g₀, mul_zero, sub_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left hv
  have h₁ := residual p hp hp₀ gp
  have h₂ := residual q hq hq₀ gq
  have hw : linear h.mixed (combination a b p q) -
      (h.lead/g.lead)*linear g.mixed (combination a b p q) = 0 := by
    unfold linear combination at *
    dsimp at *
    linear_combination a*h₁ + b*h₂
  have eq := glue_rows h g r s hh hg hn (combination a b p q)
  simpa only [gw, hw, mul_zero, sub_zero] using eq

end CubicExchange
