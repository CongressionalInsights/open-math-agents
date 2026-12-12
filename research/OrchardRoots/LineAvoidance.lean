import SignField

/-!
# A line through an arbitrary tuple escaping a finite batch of tests
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open MvPolynomial
variable {J E : Type} [Field E]

def tracePoly (b c : J → E) (F : MvPolynomial J E) : Polynomial E :=
  aeval (fun j => Polynomial.C (b j) + Polynomial.X * Polynomial.C (c j-b j)) F

lemma trace_value (b c : J → E) (F : MvPolynomial J E) (t : E) :
    (tracePoly b c F).eval t = eval (fun j => b j + t*(c j-b j)) F := by
  unfold tracePoly
  induction F using MvPolynomial.induction_on with
  | C x => simp
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,map_mul];simp

lemma move_away [Infinite E] (s : Finset (MvPolynomial J E)) :
    ∃ c : J → E, ∀ F ∈ s, F ≠ 0 → eval c F ≠ 0 := by
  let p := ∏ F ∈ s.erase 0, F
  have nz : p ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_erase.mp h).1
  have ex : ∃ c, eval c p ≠ 0 := by
    by_contra! h
    exact nz (MvPolynomial.funext (fun c => by simp [h]))
  obtain ⟨c,h⟩ := ex
  refine ⟨c,fun F hf nf => ?_⟩
  unfold p at h
  rw [map_prod] at h
  exact prod_ne_zero_iff.mp h F (mem_erase.mpr ⟨nf,hf⟩)

lemma move_eventually [TopologicalSpace E] [T1Space E] (b c : J → E)
    (F : MvPolynomial J E) (nz : eval c F ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:E), eval (fun j => b j + t*(c j-b j)) F ≠ 0 := by
  have h : tracePoly b c F ≠ 0 := by
    intro e
    have r := trace_value b c F 1
    rw [e,Polynomial.eval_zero] at r
    apply nz
    simpa using r.symm
  have f := Polynomial.finite_setOfPred_isRoot h
  have a : ∀ᶠ t in cofinite, ¬ Polynomial.IsRoot (tracePoly b c F) t := by
    apply mem_cofinite.mpr
    exact f.subset fun _ ht => not_not.mp ht
  filter_upwards [a.filter_mono (nhdsNE_le_cofinite 0)] with t ht
  rwa [←trace_value]

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.move_eventually
