import Mathlib

/-!
# Sign comparisons for slopes over a real interval
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open Polynomial
variable {p q : Polynomial ℝ} {a b c w t : ℝ} {d : ℕ}

def sg (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

lemma sg_mono : Monotone sg := by
  intro x y h
  unfold sg
  split_ifs <;> first | decide | grind

@[simp] lemma sg_zero : sg a = 1 ↔ a = 0 := by
  unfold sg
  split_ifs <;> simp_all
  linarith

lemma sg_nonneg (e : 1 ≤ sg a) : 0 ≤ a := by
  by_contra! h
  simp only [sg,if_pos h] at e
  exact (by decide : ¬ (1 : Fin 3) ≤ 0) e

lemma sg_nonpos (e : sg a ≤ 1) : a ≤ 0 := by
  by_contra! h
  simp only [sg,if_neg h.not_gt,if_neg h.ne'] at e
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) e

def traceSign (p : Polynomial ℝ) (x : ℝ) := sg (p.eval x)

lemma sign_mono (ab : a ≤ b)
    (pos : ∀ x ∈ Set.Icc a b, 1 ≤ traceSign (derivative p) x) :
    traceSign p a ≤ traceSign p b := by
  apply sg_mono
  rcases ab.eq_or_lt with eq|lt
  · rw [eq]
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope _ _ lt p.continuous.continuousOn
    (fun t _ => p.hasDerivAt t)
  have d := sg_nonneg (pos x ⟨hx.1.le,hx.2.le⟩)
  rw [r] at d
  have e := (le_div_iff₀ (sub_pos.mpr lt)).mp d
  rw [zero_mul] at e
  exact sub_nonneg.mp e

lemma sign_anti (ab : a ≤ b)
    (neg : ∀ x ∈ Set.Icc a b, traceSign (derivative p) x ≤ 1) :
    traceSign p b ≤ traceSign p a := by
  apply sg_mono
  rcases ab.eq_or_lt with eq|lt
  · rw [eq]
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope _ _ lt p.continuous.continuousOn
    (fun t _ => p.hasDerivAt t)
  have d := sg_nonpos (neg x ⟨hx.1.le,hx.2.le⟩)
  rw [r] at d
  have e := (div_le_iff₀ (sub_pos.mpr lt)).mp d
  rw [zero_mul] at e
  exact sub_nonpos.mp e

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.sign_mono
#print axioms OrchardRoots.OneCurve.sign_anti
