import WhitePair

/-!
# An explicit invertible normalization at every point
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

variable {R : Type} [Fintype R] {f : R → Vector2} {w : R → ℝ} {E : Finset R} {d : ℕ}

lemma unit_column (x : R → ℝ) (nz : ∃ r, x r ≠ 0) :
    (0 < ∑ r, x r ^ 2) ∧ ∃ a : ℝ, 0 < a ∧ ∑ r, (a*x r)^2 = 1 := by
  have p : 0 < ∑ r, x r ^ 2 := by
    obtain ⟨r,h⟩ := nz
    exact lt_of_lt_of_le (sq_pos_of_ne_zero h)
      (single_le_sum (f := fun s => x s ^ 2) (fun _ _ => sq_nonneg _) (mem_univ r))
  refine ⟨p,(Real.sqrt (∑ r, x r ^ 2))⁻¹,by positivity,?_⟩
  simp only [mul_pow,←mul_sum,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']

lemma make_unit (span : Spans f E) (size : 2 ≤ E.card) (g : good w) :
    ∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ Orthogonal (shifted f w a b c) := by
  obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp size
  have nz := span _ hr _ hs ne
  let x (t : R) := Real.sqrt (w t) * (f t).1
  let y (t : R) := Real.sqrt (w t) * (f t).2
  have independent : x r * y s - x s * y r ≠ 0 := by
    have h := mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (g r).1).ne'
      (Real.sqrt_pos.mpr (g s).1).ne') nz
    convert h using 1
    unfold x y area
    ring
  have nx : ∃ t, x t ≠ 0 := by
    by_contra! h
    exact independent (by rw [h,h];ring)
  obtain ⟨p,a,pa,aa⟩ := unit_column x nx
  let c := (∑ t, x t*y t) / ∑ t, x t^2
  let z := fun t => y t - c*x t
  have ny : ∃ t, z t ≠ 0 := by
    by_contra! h
    have hr' : y r = c*x r := sub_eq_zero.mp (h r)
    have hs' : y s = c*x s := sub_eq_zero.mp (h s)
    exact independent (by rw [hr',hs'];ring)
  obtain ⟨_,b,pb,bb⟩ := unit_column z ny
  have eq (t) : shifted f w a b c t = (a*x t,b*z t) := by
    unfold shifted x z y
    apply Prod.ext
    · rfl
    dsimp only
    unfold x
    ring
  refine ⟨a,b,c,pa.ne',pb.ne',?_⟩
  unfold Orthogonal
  simp only [eq,aa,bb,true_and,and_true]
  have dot : (∑ t, x t*z t) = 0 := by
    have e (t) : x t*z t = x t*y t - c*x t^2 := by unfold z;ring
    simp only [e,sum_sub_distrib,←mul_sum,c,div_mul_cancel₀ _ p.ne',sub_self]
  have h (t) : a*x t*(b*z t) = a*b*(x t*z t) := by ring
  simp only [h,←mul_sum,dot,mul_zero]

variable {P : Type} [Fintype P]
variable {F : P → R → Vector2} {home : R → P}

theorem normalize (frame : Frame d home F) : ∃ (v : R → ℝ) (a b c : P → ℝ),
    good v ∧ (∀ p, a p ≠ 0 ∧ b p ≠ 0 ∧ Orthogonal (shifted (F p) v (a p) (b p) (c p))) ∧
    ∀ r, (∑ p, sqLen (shifted (F p) v (a p) (b p) (c p) r)) ≤ 6/(d:ℝ) := by
  obtain ⟨v,g,small⟩ := weights frame
  choose a b c ok using fun p => make_unit (frame.2 p).2
    (frame.1.trans (frame.2 p).1) g
  refine ⟨v,a,b,c,g,ok,fun r => ?_⟩
  exact le_trans (sum_le_sum fun p _ =>
    (row_ratio g (frame.pos g p) (ok p).2.2 r).le) (small r)

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.normalize
