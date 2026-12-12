import Mathlib

/-!
# Reading a rational equation one variable at a time
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open MvPolynomial

variable {r : ℕ}
abbrev Model (r : ℕ) := MvPolynomial (Fin r) ℚ

def test (F : Model r) (v : Fin r → Polynomial ℝ) :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ)) v F

lemma test_bound (F : Model r) : ∃ D : ℕ, ∀ v : Fin r → Polynomial ℝ,
    (∀ i, (v i).natDegree ≤ 1) → (test F v).natDegree ≤ D := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun v _ => by simp [test]⟩
  | add p q hp hq =>
    obtain ⟨d,a⟩ := hp
    obtain ⟨e,b⟩ := hq
    refine ⟨max d e,fun v h => ?_⟩
    rw [show test (p+q) v = test p v + test q v from map_add ..]
    exact (Polynomial.natDegree_add_le ..).trans (max_le_max (a v h) (b v h))
  | mul_X p i h =>
    obtain ⟨d,a⟩ := h
    refine ⟨d+1,fun v hv => ?_⟩
    rw [show test (p*X i) v = test p v * v i by
      simp only [test,map_mul,eval₂Hom_X']]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (a v hv) (hv i))

def splice (w : Fin r → ℚ) (v : Fin r → ℝ) (n : ℕ) (j : Fin r) :=
  if j.val < n then v j else (w j : ℝ)

def singleVar (w : Fin r → ℚ) (v : Fin r → ℝ) (i j : Fin r) : Polynomial ℝ :=
  if j < i then Polynomial.C (v j) else
    if j = i then Polynomial.X else Polynomial.C (w j : ℝ)

lemma eval_test (F : Model r) (v : Fin r → Polynomial ℝ) (a : ℝ) :
    Polynomial.eval a (test F v) = aeval (fun j => Polynomial.eval a (v j)) F := by
  let f := Polynomial.evalRingHom a
  have eq : f.comp (Polynomial.C.comp (algebraMap ℚ ℝ)) = algebraMap ℚ ℝ :=
    Subsingleton.elim _ _
  have h := hom_eval₂ F (Polynomial.C.comp (algebraMap ℚ ℝ)) f v
  rw [eq] at h
  exact h

lemma init_ne {F : Model r} (nz : F ≠ 0) :
    ∃ w : Fin r → ℚ, aeval (fun i => (w i : ℝ)) F ≠ 0 := by
  by_contra! h
  apply nz
  apply MvPolynomial.funext
  intro w
  apply (algebraMap ℚ ℝ).injective
  have e := hom_eval₂ F (RingHom.id ℚ) (algebraMap ℚ ℝ) w
  rw [RingHom.comp_id] at e
  rw [map_zero,map_zero]
  exact e.trans (h _)

lemma first_zero {F : Model r} {w : Fin r → ℚ} {v : Fin r → ℝ}
    (nz : aeval (fun i => (w i : ℝ)) F ≠ 0) (zero : aeval v F = 0) :
    ∃ i : Fin r, (test F (singleVar w v i)) ≠ 0 ∧
      Polynomial.eval (v i) (test F (singleVar w v i)) = 0 := by
  let P (n : ℕ) := aeval (splice w v n) F = 0
  have top : P r := by
    have eq : splice w v r = v := funext fun j => if_pos j.isLt
    unfold P
    rw [eq,zero]
  have h : ∃ n, P n := ⟨r,top⟩
  have lo : ¬ P 0 := by
    have eq : splice w v 0 = fun i => (w i : ℝ) :=
      funext fun j => if_neg (Nat.not_lt_zero j.val)
    unfold P
    rw [eq]
    exact nz
  have t := Nat.find_spec h
  have z : 0 < Nat.find h := Nat.pos_of_ne_zero (fun e => lo (e ▸ t))
  let i : Fin r := ⟨Nat.find h-1,by have := Nat.find_min' h top;omega⟩
  have hi : i.val+1 = Nat.find h := by dsimp [i];omega
  have before : ¬P i.val := Nat.find_min h (by omega)
  have after : P (i.val+1) := hi.symm ▸ t
  have initially : (fun j => Polynomial.eval (w i : ℝ) (singleVar w v i j)) =
      splice w v i.val := by
    funext j
    rcases lt_trichotomy j i with e|e|e
    · simp [singleVar,splice,e,Fin.lt_def.mp e]
    · subst j;simp [singleVar,splice]
    · simp [singleVar,splice,e.ne',e.not_gt,(Fin.lt_def.mp e).not_gt]
  have at_value : (fun j => Polynomial.eval (v i) (singleVar w v i j)) =
      splice w v (i.val+1) := by
    funext j
    rcases lt_trichotomy j i with e|e|e
    · simp [singleVar,splice,e,Nat.lt_succ_of_lt (Fin.lt_def.mp e)]
    · subst j;simp [singleVar,splice]
    · simp [singleVar,splice,e.ne',e.not_gt,e.not_ge]
  refine ⟨i,?_,by rw [eval_test,at_value];exact after⟩
  intro he
  apply before
  unfold P
  rw [←initially,←eval_test,he,Polynomial.eval_zero]

end
end OrchardRoots.History

#print axioms OrchardRoots.History.first_zero
