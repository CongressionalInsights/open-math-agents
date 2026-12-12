import Oblique

/-!
# Cutting the space of quadratics on a list of actual pivots
-/

namespace OrchardRoots.Web
open Motion Finset MvPolynomial
open scoped Classical
noncomputable section

variable {r : ℕ}

abbrev Q := restrictTotalDegree (Fin 2) ℝ 2

def conics (Y : Fin r → P) : Submodule ℝ Curve :=
  Q ⊓ ⨅ i, LinearMap.ker (aeval (atPt (Y i)) : Curve →ₐ[ℝ] ℝ).toLinearMap

lemma conics_le (Y : Fin r → P) : conics Y ≤ Q := inf_le_left

instance finite_conics (Y : Fin r → P) : Module.Finite ℝ (conics Y) :=
  Module.Finite.of_injective (Submodule.inclusion (conics_le Y))
    (Submodule.inclusion_injective _)

lemma mem_conics {F : Curve} {Y : Fin r → P} :
    F ∈ conics Y ↔ F.totalDegree ≤ 2 ∧ ∀ i, value F (Y i) = 0 := by
  simp only [conics,Q,Submodule.mem_inf,mem_restrictTotalDegree,Submodule.mem_iInf,
    LinearMap.mem_ker,AlgHom.toLinearMap_apply,aeval_eq_eval,value]

def restDim (Y : Fin r → P) := Module.finrank ℝ (conics Y)
def dimQ := Module.finrank ℝ Q

def push {α : Type} (v : α) (V : Fin r → α) : Fin (r+1) → α := Fin.cons v V

lemma push_head {α : Type} (v : α) (V : Fin r → α) : push v V 0 = v := rfl

lemma push_tail {α : Type} (v : α) (V : Fin r → α) (i : Fin r) : push v V i.succ = V i :=
  Fin.cons_succ ..

lemma test_conic (Y : Fin r → P) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ p, value F p ≠ 0 →
      restDim (push p Y) = 0 ∨ restDim (push p Y) < restDim Y := by
  have sub (p : P) : conics (push p Y) ≤ conics Y := by
    intro G hg
    obtain ⟨gd,h⟩ := mem_conics.mp hg
    exact mem_conics.mpr ⟨gd,fun i => by simpa only [push_tail] using h i.succ⟩
  by_cases e : conics Y = ⊥
  · refine ⟨1,one_ne_zero,by simp,fun p _ => Or.inl (Submodule.finrank_eq_zero.mpr ?_)⟩
    exact bot_unique ((sub _).trans_eq e)
  obtain ⟨F,hf,nf⟩ := (Submodule.ne_bot_iff _).mp e
  refine ⟨F,nf,(mem_conics.mp hf).1,fun p h => Or.inr
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (sub p) ?_))⟩
  intro rev
  exact h ((mem_conics.mp (rev hf)).2 0)

lemma conic_zero {Y : Fin r → P} (e : restDim Y = 0) {F : Curve} (d : F.totalDegree ≤ 2)
    (van : ∀ i, value F (Y i) = 0) : F = 0 :=
  (Submodule.finrank_eq_zero.mp e).le (mem_conics.mpr ⟨d,van⟩)

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.test_conic
