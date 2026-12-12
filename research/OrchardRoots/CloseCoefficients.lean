import SignField

/-!
# Arithmetic and polynomial evaluation at convergent germs
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Polynomial
variable {A : Type} {u : Ultrafilter A} {E F : Type} [Field E] [Field F]

def constMap (u : Ultrafilter A) (E : Type) [Field E] : E →+* Ultra u E where
  toFun e := Germ.ofFun fun _ => e
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [TopologicalSpace E]

def Near (c : Ultra u E) (v : E) := c.Tendsto (𝓝 v)

lemma same (e : E) : Near (constMap u E e) e := Germ.coe_tendsto.mpr tendsto_const_nhds

variable {a b : Ultra u E} {x y : E}

section
variable [IsTopologicalDivisionRing E]

lemma Near.add (ha : Near a x) (hb : Near b y) : Near (a+b) (x+y) := by
  induction a using Germ.inductionOn with
  | h a =>
    induction b using Germ.inductionOn with
    | h b =>
      exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp ha).add (Germ.coe_tendsto.mp hb))

lemma Near.mul (ha : Near a x) (hb : Near b y) : Near (a*b) (x*y) := by
  induction a using Germ.inductionOn with
  | h a =>
    induction b using Germ.inductionOn with
    | h b =>
      exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp ha).mul (Germ.coe_tendsto.mp hb))

lemma Near.inv (ha : Near a x) (nx : x ≠ 0) : Near a⁻¹ x⁻¹ := by
  induction a using Germ.inductionOn with
  | h a =>
    exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp ha).inv₀ nx)

lemma Near.pow (ha : Near a x) (n : ℕ) : Near (a^n) (x^n) := by
  induction a using Germ.inductionOn with
  | h a =>
    exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp ha).pow n)

lemma eval_near {f : F →+* Ultra u E} {g : F →+* E}
    (close : ∀ r, Near (f r) (g r)) (p : F[X]) (c : E) :
    Near ((p.map f).eval (constMap u E c)) ((p.map g).eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,Polynomial.map_add,eval_add,eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [map_monomial,eval_monomial]
    exact (close a).mul ((same c).pow n)
end

variable [LinearOrder E] [OrderTopology E]

lemma Near.neg_sign (ha : Near a x) (h : x < 0) : a < 0 := by
  induction a using Germ.inductionOn with
  | h a => exact Germ.coe_lt.mpr ((Germ.coe_tendsto.mp ha).eventually_lt_const h)

lemma Near.pos_sign (ha : Near a x) (h : 0 < x) : 0 < a := by
  induction a using Germ.inductionOn with
  | h a => exact Germ.coe_lt.mpr ((Germ.coe_tendsto.mp ha).eventually_const_lt h)

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.eval_near
#print axioms OrchardRoots.Shift.Near.pos_sign
