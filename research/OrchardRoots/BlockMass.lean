import Mathlib

/-!
# A two-column determinant and its loss after scaling one row
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section


abbrev Vector2 := ℝ × ℝ

def area (u v : Vector2) := u.1*v.2 - u.2*v.1

variable {R : Type} [Fintype R] {f : R → Vector2} {w : R → ℝ} {E : Finset R}

def good (w : R → ℝ) : Prop := ∀ t, 0 < w t ∧ w t ≤ 1

def entry (f : R → Vector2) (w : R → ℝ) (r s : R) :=
  w r * w s * area (f r) (f s) ^ 2

def loss (f : R → Vector2) (w : R → ℝ) (r : R) := ∑ s, entry f w r s

def mass (f : R → Vector2) (w : R → ℝ) := (∑ r, loss f w r) / 2

def reduce (w : R → ℝ) (t r : R) := if r = t then w r / 2 else w r

def Spans (f : R → Vector2) (E : Finset R) :=
  ∀ r ∈ E, ∀ s ∈ E, r ≠ s → area (f r) (f s) ≠ 0

omit [Fintype R] in
lemma allowed (g : good w) (t : R) : good (reduce w t) := by
  intro r
  have := g r
  unfold reduce
  split <;> constructor <;> linarith

omit [Fintype R] in
lemma nonneg (g : good w) (r s : R) : 0 ≤ entry f w r s :=
  mul_nonneg (mul_pos (g _).1 (g _).1).le (sq_nonneg _)

lemma edge_le (g : good w) (r s : R) : entry f w r s / 2 ≤ mass f w := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  have a : entry f w r s ≤ loss f w r :=
    single_le_sum (fun t _ => nonneg g r t) (mem_univ s)
  exact a.trans (single_le_sum (f := loss f w) (fun b _ =>
    sum_nonneg (fun t _ => nonneg g b t)) (mem_univ r))

lemma pos (span : Spans f E) (size : 2 ≤ E.card) (g : good w) : 0 < mass f w := by
  obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp size
  refine lt_of_lt_of_le ?_ (edge_le g r s)
  exact half_pos (mul_pos (mul_pos (g _).1 (g _).1) (sq_pos_of_ne_zero (span r hr s hs ne)))

omit [Fintype R] in
lemma symmetric (r s : R) : entry f w r s = entry f w s r := by
  unfold entry area
  ring

lemma halve (f : R → Vector2) (w : R → ℝ) (t : R) :
    mass f (reduce w t) = mass f w - loss f w t / 2 := by
  have e (r s : R) : entry f (reduce w t) r s =
      entry f w r s - (if r = t then entry f w t s / 2 else 0) -
        (if s = t then entry f w t r / 2 else 0) := by
    by_cases hr : r = t <;> by_cases hs : s = t <;>
      simp only [entry,reduce,hr,hs,if_true,if_false,area] <;> ring
  unfold mass loss
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,← ite_sum_zero,← sum_div]
  ring

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.pos
#print axioms OrchardRoots.Balance.halve
