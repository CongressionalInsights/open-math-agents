import BlockBound

/-!
# Bounded infinitesimal degrees of freedom from sparse pairs and independent directions
-/

namespace OrchardRoots.Balance
open Finset Module
open scoped Classical
noncomputable section

variable {P R : Type} [Fintype P] [Fintype R] {d : ℕ}
variable {f : P → R → Vector2} {home : R → P} {w : R → ℝ}

def dot2 (x y : Vector2) := x.1*y.1 + x.2*y.2

def flex (f : P → R → Vector2) : Submodule ℝ (P → Vector2) where
  carrier := {u | ∀ r, ∑ p, dot2 (f p r) (u p) = 0}
  zero_mem' := by simp [dot2]
  add_mem' := by
    intro x y hx hy r
    have eq (p) : dot2 (f p r) ((x+y) p) = dot2 (f p r) (x p) + dot2 (f p r) (y p) := by
      simp only [dot2,Pi.add_apply,Prod.fst_add,Prod.snd_add]
      ring
    simp only [eq,sum_add_distrib,hx r,hy r,zero_add]
  smul_mem' := by
    intro c x hx r
    have eq (p) : dot2 (f p r) ((c • x) p) = c * dot2 (f p r) (x p) := by
      simp only [dot2,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    simp only [eq,←mul_sum,hx r,mul_zero]

def move (a b c : P → ℝ) (u : P → Vector2) (i : P × Bool) :=
  if i.2 then ((u i.1).1 + c i.1 * (u i.1).2) / a i.1 else (u i.1).2 / b i.1

variable {a b c : P → ℝ}

omit [Fintype R] in
lemma move_solves (ok : ∀ p, a p ≠ 0 ∧ b p ≠ 0) (u : flex f) (r : R) :
    ∑ j, cols (changed f w a b c) j r * move a b c u.val j = 0 := by
  rw [Fintype.sum_prod_type]
  have eq (p : P) :
      (∑ i, cols (changed f w a b c) (p,i) r * move a b c u.val (p,i)) =
      Real.sqrt (w r) * dot2 (f p r) (u.val p) := by
    rw [Fintype.sum_bool]
    simp only [cols,coord,changed,shifted,move,if_true,Bool.false_eq_true,if_false,dot2]
    obtain ⟨u',v'⟩ := ok p
    field_simp
    ring
  simp only [eq,←mul_sum,u.property r,mul_zero]

def transport (w : R → ℝ) (c : P → ℝ) (ok : ∀ p, a p ≠ 0 ∧ b p ≠ 0) :
    flex f →ₗ[ℝ] solutions (cols (changed f w a b c)) where
  toFun u := ⟨WithLp.toLp 2 (move a b c u.val),move_solves ok u⟩
  map_add' x y := by
    apply Subtype.ext
    ext ⟨p,i⟩
    change move a b c (x.val + y.val) (p,i) = move a b c x.val (p,i) + move a b c y.val (p,i)
    cases i <;> simp [move] <;> ring
  map_smul' m x := by
    apply Subtype.ext
    ext ⟨p,i⟩
    change move a b c (m • x.val) (p,i) = m * move a b c x.val (p,i)
    cases i <;> simp [move] <;> ring

omit [Fintype R] in
lemma injective_transport (ok : ∀ p, a p ≠ 0 ∧ b p ≠ 0) :
    Function.Injective (transport (f := f) w c ok) := by
  intro x y h
  apply Subtype.ext
  funext p
  have e : ∀ i, move a b c x.val (p,i) = move a b c y.val (p,i) :=
    fun i => congrArg (fun z : solutions (cols (changed f w a b c)) => z.val (p,i)) h
  have s : (x.val p).2 / b p = (y.val p).2 / b p := e false
  have t : ((x.val p).1 + c p * (x.val p).2) / a p =
      ((y.val p).1 + c p * (y.val p).2) / a p := e true
  have snd := (div_left_inj' (ok p).2).mp s
  rw [snd] at t
  exact Prod.ext (add_right_cancel ((div_left_inj' (ok p).1).mp t)) snd

theorem dimension {t : ℕ} (frame : Frame d home f) (h : Sparse f t) :
    d * finrank ℝ (flex f) ≤ 12 * t * Fintype.card P := by
  obtain ⟨v,a,b,c,_,ok,small⟩ := normalize frame
  have nz := fun p => And.intro (ok p).1 (ok p).2.1
  have inj := LinearMap.finrank_le_finrank_of_injective
    (injective_transport (f := f) (w := v) (c := c) nz)
  have bd := block_nullity (d := d) (h.changed_sparse v a b c) (fun p => (ok p).2.2) small
  have dp : 0 < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) frame.1)
  have up : (d:ℝ) * finrank ℝ (flex f) ≤ 12 * t * (Fintype.card P : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr inj).trans bd) dp.le) ?_
    field_simp
    exact le_of_eq (by ring)
  exact_mod_cast up

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.dimension
