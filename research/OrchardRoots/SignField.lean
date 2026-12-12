import Mathlib

/-!
# Sign changes and polynomial roots in ordered ultrapowers
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Polynomial
variable {A J I : Type} {u : Ultrafilter A}
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]

abbrev Ultra (u : Ultrafilter A) (E : Type) := Germ (u : Filter A) E

def rootIVT (E : Type) [Field E] [LinearOrder E] : Prop :=
  ∀ (p : E[X]) (a b : E), p.eval a < 0 → 0 < p.eval b → ∃ t, p.eval t = 0

theorem real_ivt : rootIVT ℝ := by
  intro p a b ha hb
  exact intermediate_value_univ a b p.continuous ⟨ha.le,hb.le⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma lift_poly (p : (Ultra u E)[X]) :
    ∃ r : A → E[X], ∀ x : A → E, p.eval (Germ.ofFun x) =
      (Germ.ofFun (fun a => (r a).eval (x a)) : Ultra u E) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨fun a => r a + s a,fun x => ?_⟩
    simp only [eval_add,hr,hs]
    rfl
  | monomial n a =>
    induction a using Germ.inductionOn with
    | h a =>
      refine ⟨fun i => monomial n (a i),fun x => ?_⟩
      simp only [eval_monomial]
      rfl

omit [IsStrictOrderedRing E] in
theorem ultra_ivt (h : rootIVT E) (u : Ultrafilter A) : rootIVT (Ultra u E) := by
  intro p a b
  obtain ⟨r,hr⟩ := lift_poly p
  induction a using Germ.inductionOn with
  | h a =>
    induction b using Germ.inductionOn with
    | h b =>
      intro neg pos
      rw [hr] at neg pos
      have ep : ∀ᶠ i in (u : Filter A), 0 < (r i).eval (b i) := Germ.coe_lt.mp pos
      have en : ∀ᶠ i in (u : Filter A), (r i).eval (a i) < 0 := Germ.coe_lt.mp neg
      let t (i : A) := if ex : ∃ x, (r i).eval x = 0 then ex.choose else 0
      refine ⟨Germ.ofFun t,?_⟩
      rw [hr]
      apply Germ.coe_eq.mpr
      filter_upwards [en,ep] with i hn hp
      change (r i).eval (t i) = 0
      have ex := h (r i) (a i) (b i) hn hp
      rw [show t i = ex.choose by simp only [t,dif_pos ex]]
      exact ex.choose_spec

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.real_ivt
#print axioms OrchardRoots.Shift.ultra_ivt
