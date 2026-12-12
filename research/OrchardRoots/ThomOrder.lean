import SignComparison

/-!
# A two-polynomial version of Thom sign comparison
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open Polynomial
variable {p q : Polynomial ℝ} {a b c w t : ℝ} {d : ℕ}

def Same (p q : Polynomial ℝ) (a b c w : ℝ) :=
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c w, traceSign p x = traceSign q y

lemma reverse_step (ab : a ≤ b) (cw : c ≤ w)
    (h : Same (derivative p) (derivative q) a b c w)
    (e : traceSign p a = traceSign q w) (f : traceSign p b = traceSign q c) :
    Same p q a b c w := by
  intro x hx y hy
  have left (s) (hs : s ∈ Set.Icc a b) := h s hs c (Set.left_mem_Icc.mpr cw)
  have right (s) (hs : s ∈ Set.Icc c w) :
      traceSign (derivative q) s = traceSign (derivative q) c :=
    (h a (Set.left_mem_Icc.mpr ab) s hs).symm.trans (left a (Set.left_mem_Icc.mpr ab))
  rcases le_total 1 (traceSign (derivative q) c) with pos|neg
  · have hp (s) (hs : s ∈ Set.Icc a b) := pos.trans_eq (left s hs).symm
    have hq (s) (hs : s ∈ Set.Icc c w) := pos.trans_eq (right s hs).symm
    exact le_antisymm
      ((sign_mono hx.2 (fun _ ht => hp _ ⟨hx.1.trans ht.1,ht.2⟩)).trans
        (f.le.trans (sign_mono hy.1 (fun _ ht => hq _ ⟨ht.1,ht.2.trans hy.2⟩))))
      ((sign_mono hy.2 (fun _ ht => hq _ ⟨hy.1.trans ht.1,ht.2⟩)).trans
        (e.ge.trans (sign_mono hx.1 (fun _ ht => hp _ ⟨ht.1,ht.2.trans hx.2⟩))))
  have hp (s) (hs : s ∈ Set.Icc a b) := (left s hs).trans_le neg
  have hq (s) (hs : s ∈ Set.Icc c w) := (right s hs).trans_le neg
  exact le_antisymm
    ((sign_anti hx.1 (fun _ ht => hp _ ⟨ht.1,ht.2.trans hx.2⟩)).trans
      (e.le.trans (sign_anti hy.2 (fun _ ht => hq _ ⟨hy.1.trans ht.1,ht.2⟩))))
    ((sign_anti hy.1 (fun _ ht => hq _ ⟨ht.1,ht.2.trans hy.2⟩)).trans
      (f.ge.trans (sign_anti hx.2 (fun _ ht => hp _ ⟨hx.1.trans ht.1,ht.2⟩))))

def code (p : Polynomial ℝ) (x : ℝ) (d : ℕ) (i : Fin (d+1)) :=
  traceSign (derivative^[i.val] p) x

lemma code_zero (p : Polynomial ℝ) (x : ℝ) (d : ℕ) :
    code p x d 0 = traceSign p x := rfl

lemma shorten (e : code p a (d+1) = code q w (d+1)) :
    code (derivative p) a d = code (derivative q) w d := by
  funext i
  have f := congrFun e i.succ
  simpa only [code,Fin.val_succ,Function.iterate_succ_apply] using f

lemma reverse_signs (ab : a ≤ b) (cw : c ≤ w)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (h : code p a d = code q w d) (g : code p b d = code q c d) :
    Same p q a b c w := by
  induction d generalizing p q with
  | zero =>
    have h₀ : traceSign p a = traceSign q w := congrFun h 0
    intro x _ y _
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dp),
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero dq)] at h₀ ⊢
    simpa only [traceSign,eval_C] using h₀
  | succ d ih =>
    refine reverse_step ab cw (ih ?_ ?_ (shorten h) (shorten g)) (congrFun h 0) (congrFun g 0)
    · exact (natDegree_derivative_le p).trans (by omega)
    exact (natDegree_derivative_le q).trans (by omega)

/-- The same derivative signs at the roots and at the probes are incompatible
with opposite strict orders. This works even for multiple roots. -/
lemma thom (ab : a < b) (cw : c ≤ w)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (nz : p ≠ 0) (zero : p.eval a = 0)
    (h : code p a d = code q w d) : code p b d ≠ code q c d := by
  intro g
  have s := reverse_signs ab.le cw dp dq h g
  apply nz
  apply eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ (Set.Icc_infinite ab)
  intro x hx
  have h₀ : traceSign p a = traceSign q w := congrFun h 0
  have e := (s x hx w (Set.right_mem_Icc.mpr cw)).trans h₀.symm
  change p.eval x = 0
  exact sg_zero.mp (e.trans (sg_zero.mpr zero))

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.reverse_signs
#print axioms OrchardRoots.OneCurve.thom
