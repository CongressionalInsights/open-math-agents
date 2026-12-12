import GramBound
import UnitColumns

/-!
# Nullity after changing coordinates at each label
-/

namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section

variable {P R : Type} [Fintype P] [Fintype R] {d : ℕ}
variable {f : P → R → Vector2} {home : R → P} {w : R → ℝ}

def coord (z : Vector2) (i : Bool) := if i then z.1 else z.2

def cols (f : P → R → Vector2) (j : P × Bool) (r : R) := coord (f j.1 r) j.2

def Sparse (f : P → R → Vector2) (t : ℕ) :=
  ∀ p q, p ≠ q → ∃ T : Finset R, T.card ≤ t ∧ ∀ r ∉ T, f p r = 0 ∨ f q r = 0

def changed (f : P → R → Vector2) (w : R → ℝ) (a b c : P → ℝ) (p : P) :=
  shifted (f p) w (a p) (b p) (c p)

omit [Fintype P] [Fintype R] in
lemma Sparse.changed_sparse {t : ℕ} (h : Sparse f t) (w : R → ℝ) (a b c : P → ℝ) :
    Sparse (changed f w a b c) t := by
  intro p q ne
  obtain ⟨T,k,H⟩ := h p q ne
  have e (p r) (z : f p r = 0) : changed f w a b c p r = 0 := by
    simp [changed,shifted,z,Prod.mk_zero_zero]
  exact ⟨T,k,fun r hr => (H r hr).imp (e p r) (e q r)⟩

omit [Fintype P] in
lemma Sparse.overlap {t : ℕ} (h : Sparse f t) (o : ∀ p, Orthogonal (f p)) :
    Overlap (cols f) t := by
  rintro ⟨p,i⟩ ⟨q,j⟩
  by_cases eq : p = q
  · left
    subst q
    obtain ⟨u,v,z⟩ := o p
    have rev : (∑ r, (f p r).2 * (f p r).1) = 0 :=
      (sum_congr rfl (fun _ _ => mul_comm _ _)).trans v
    cases i <;> cases j <;> simp [gramError,cols,coord,←sq,u,v,z,rev]
  obtain ⟨T,k,H⟩ := h p q eq
  refine Or.inr ⟨fun g => eq (congrArg Prod.fst g),T,k,fun r hr => ?_⟩
  rcases H r hr with e|e <;> simp [cols,e,coord]

omit [Fintype R] in
lemma row_square (f : P → R → Vector2) (r : R) :
    ∑ i, (cols f i r)^2 = ∑ p, sqLen (f p r) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,cols,coord,Bool.false_eq_true,if_false,if_true,sqLen]

theorem block_nullity {t : ℕ} (h : Sparse f t) (o : ∀ p, Orthogonal (f p))
    (small : ∀ r, ∑ p, sqLen (f p r) ≤ 6/(d:ℝ)) :
    (finrank ℝ (solutions (cols f)) : ℝ) ≤ t * (6/(d:ℝ)) * (2 * Fintype.card P) := by
  refine nullity_bound (h.overlap o) (fun r => (row_square f r).le.trans (small r)) ?_
  simp only [row_square]
  rw [sum_comm]
  have e (p : P) : (∑ r, sqLen (f p r)) = 2 := by
    simp only [sqLen,sum_add_distrib,(o p).1,(o p).2.2,one_add_one_eq_two]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_comm]

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.block_nullity
