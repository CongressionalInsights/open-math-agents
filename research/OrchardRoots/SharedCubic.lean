import CubicWitness

/-!
# A single descended cubic through all three roots
-/

namespace OrchardRoots.Local
open OrchardRoots.Web
open scoped Classical
noncomputable section

open Derivation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def formula (a b c d e f g h i j x y : L) :=
  a + b*x + c*y + d*x^2 + e*x*y + f*y^2 + g*x^3 + h*x^2*y + i*x*y^2 + j*y^3

def Simul (K : Type*) [Field K] [Algebra K L] (x y s t z w : L) :=
  ∃ a b c d e f g h i j : L,
    Fixed K a ∧ Fixed K b ∧ Fixed K c ∧ Fixed K d ∧ Fixed K e ∧ Fixed K f ∧
    Fixed K g ∧ Fixed K h ∧ Fixed K i ∧ Fixed K j ∧
    (g ≠ 0 ∨ h ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) ∧
    formula a b c d e f g h i j x y = 0 ∧
    formula a b c d e f g h i j s t = 0 ∧
    formula a b c d e f g h i j z w = 0

set_option maxHeartbeats 2600000 in
theorem descend_all [CharZero L] {a b c d u v x p q : L} {E : Derivation K L L}
    (ev : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (ha : Link u v E 0 a) (hb : Link u v E a b) (hc : Link u v E b c)
    (hd : Link u v E c d) (ed : E d = 0) (nd : d ≠ 0)
    (root : a + b*x + c*x^2 + d*x^3 = 0) (root' : a + b*p + c*p^2 + d*p^3 = 0)
    (root'' : a + b*q + c*q^2 + d*q^3 = 0) :
    Simul K x (u*x+v) p (u*p+v) q (u*q+v) := by
  have ec := hd.stop ev du ed
  have eb := (hc.shift ev).stop ev du ec
  have ea := ((hb.shift ev).shift ev).stop ev du eb
  have ha' := ha.shift ev
  have ha'' := ha'.shift ev
  have ha''' := ha''.shift ev
  have hb' := hb.shift ev
  have hb'' := hb'.shift ev
  have hc' := hc.shift ev
  refine ⟨6*a - 6*v*E a + 3*v*v*E (E a) - v*v*v*E (E (E a)),
    6*b - 6*v*E b + 3*v*v*E (E b) - 6*u*E a + 6*u*v*E (E a) - 3*u*v*v*E (E (E a)),
    6*E a - 6*v*E (E a) + 3*v*v*E (E (E a)),
    6*c - 6*v*E c - 6*u*E b + 6*u*v*E (E b) + 3*u*u*E (E a) - 3*u*u*v*E (E (E a)),
    6*E b - 6*v*E (E b) - 6*u*E (E a) + 6*u*v*E (E (E a)),
    3*E (E a) - 3*v*E (E (E a)),
    6*d - 6*u*E c + 3*u*u*E (E b) - u*u*u*E (E (E a)),
    6*E c - 6*u*E (E b) + 3*u*u*E (E (E a)),
    3*E (E b) - 3*u*E (E (E a)), E (E (E a)), ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_11 =>
    by_contra! h
    obtain ⟨g,h,i,j⟩ := h
    apply nd
    linear_combination g/6 + u*h/6 + u^2*i/6 + u^3*j/6
  case refine_12 =>
    unfold formula
    exact ⟨by linear_combination 6 * root, by linear_combination 6 * root',
      by linear_combination 6 * root''⟩
  all_goals
    intro H
    simp only [map_add,map_sub,leibniz,smul_eq_mul,vanish_ofNat H 6,vanish_ofNat H 3,ha H,ha' H,ha'' H,
      ha''' H,hb H,hb' H,hb'' H,hc H,hc' H,hd H,ed,ec,eb,ea,map_zero]
    ring

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.descend_all
