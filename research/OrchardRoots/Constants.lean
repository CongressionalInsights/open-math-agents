import Velocities
import AvoidCurve

/-!
# Constant coefficients in fields of samples

A polynomial over the coefficient field with a root in the larger
field of samples has a root in the coefficient field. Choose one real
root per index wherever possible and apply this to a minimal polynomial.
-/

namespace OrchardRoots.Web
open Filter Polynomial Motion
open scoped Classical
noncomputable section

abbrev Base := ↥coeffField

def specialize (p : Polynomial (ℕ → ℝ)) (n : ℕ) :=
  Polynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p

lemma past_eval (x : Tests → ℝ) (p : Polynomial (ℕ → ℝ)) :
    aeval (sample x) (Polynomial.map param p) =
      sample fun s => (specialize p (cost s)).eval (x s) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [specialize,Polynomial.map_add,map_add,hp,hq,eval_add]
    rfl
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,specialize,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,map_mul,map_pow,Polynomial.map_X,aeval_C,aeval_X,eval_mul,eval_C,
      eval_pow,eval_X]
    rfl

lemma root_down (p : Polynomial Base) (x : Limit) (hit : aeval x p = 0) :
    ∃ y : Base, aeval (algebraMap Base Limit y) p = 0 := by
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective param onto p
  induction x using Germ.inductionOn with
  | _ x =>
    change aeval (sample x) (Polynomial.map param p) = 0 at hit
    rw [past_eval] at hit
    let R (n : ℕ) (r : ℝ) := (specialize p n).eval r = 0
    have hh (n : ℕ) : ∃ y : ℝ, ∀ r, R n r → R n y := by
      by_cases e : ∃ r, R n r
      · exact ⟨e.choose,fun _ _ => e.choose_spec⟩
      exact ⟨0,fun r h => False.elim (e ⟨r,h⟩)⟩
    choose y hy using hh
    refine ⟨param y,?_⟩
    change aeval (sample (y ∘ cost)) (Polynomial.map param p) = 0
    rw [past_eval]
    have e : ∀ᶠ s in along, R (cost s) (x s) := (Germ.coe_eq (g := fun _ => 0)).mp hit
    exact (Germ.coe_eq (g := fun _ => 0)).mpr (e.mono fun s hs => hy _ (x s) hs)

theorem fixed_down {x : Limit} (h : Fixed Base x) :
    ∃ y : ℕ → ℝ, sample (y ∘ cost) = x := by
  have hi : IsIntegral Base x := (algebraic_of_fixed h).isIntegral
  obtain ⟨y,hy⟩ := root_down _ x (minpoly.aeval Base x)
  have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hi) hy (minpoly.monic hi)
  have hx := minpoly.aeval Base x
  rw [e,minpoly.eq_X_sub_C,map_sub,aeval_X,aeval_C,sub_eq_zero] at hx
  obtain ⟨f,rfl⟩ := onto y
  exact ⟨f,hx.symm⟩

lemma fixed_sample (x : ℕ → ℝ) : Fixed Base (sample (x ∘ cost)) :=
  fun H => H.map_algebraMap (param x)

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.fixed_down
