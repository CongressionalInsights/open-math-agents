import ProbeSwitch

/-!
# Allowing fibers which lie entirely in the curve
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

variable {F : Form} {d : ℕ} {h u v t a b w s : ℝ} {g : ℝ → ℕ}

lemma regular_probe (nz : F ≠ 0) (h : ℝ) : ∃ c : ℝ, probe h c 0 F ≠ 0 := by
  by_contra! all
  apply nz
  apply MvPolynomial.funext
  intro x
  have z := probe_value h (x 1) 0 (x 0 + h*x 1) F
  rw [all,Polynomial.eval_zero,slice_value,zero_mul,sub_zero,add_sub_cancel_right] at z
  rw [show ![x 0,x 1] = x by funext i;fin_cases i <;> rfl] at z
  rw [map_zero]
  exact z.symm

/-- Every reversal of the test in a single ordered group with one root code
costs a distinct root of a nonzero univariate polynomial. -/
lemma cut_groups (nz : F ≠ 0) (low : F.totalDegree ≤ d) (h u v : ℝ) (mg : Monotone g) :
    ∃ R : Finset ℕ, R.card ≤ (d+2)*d ∧
      ∀ a b s w : ℝ, g a = g b → (slice h a F).eval s = 0 →
        code (slice h a F) s d = code (slice h b F) w d →
        s < u-v*a → u-v*b ≤ w → g a ∈ R := by
  obtain ⟨c,ne⟩ := regular_probe nz h
  let P := probe h c 0 F
  refine ⟨switches F d h u v g ∪ P.roots.toFinset.image g,?_,?_⟩
  · refine (card_union_le ..).trans ((Nat.add_le_add (switches_card low h u v g)
      (card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((low_probe ..).trans low))))).trans_eq ?_)
    ring
  intro a b s w eq zero same below above
  apply mem_union.mpr
  by_cases e : slice h a F = 0
  · have z : P.eval a = 0 := by unfold P;rw [probe_value,e,Polynomial.eval_zero]
    exact Or.inr (mem_image_of_mem g (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots ne).mpr z)))
  exact Or.inl (switch_at low mg eq e zero same below above)

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.regular_probe
#print axioms OrchardRoots.OneCurve.cut_groups
