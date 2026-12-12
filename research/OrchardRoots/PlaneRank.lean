import CoverCount

/-!
# The dimension of plane polynomials and finite interpolation
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


abbrev space (d : ℕ) := restrictTotalDegree (Fin 2) ℝ d

private lemma pair_sum (a : Fin 2 →₀ ℕ) :
    (a.sum fun _ e => e) = a 0 + a 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

private def triangle (d : ℕ) :
    {a : Fin 2 →₀ ℕ // (a.sum fun _ e => e) ≤ d} ≃ (Σ i : Fin (d+1), Fin (i+1)) where
  toFun a := by
    have h := a.2
    rw [pair_sum] at h
    exact ⟨⟨a.1 0 + a.1 1,by omega⟩,⟨a.1 0,by dsimp; omega⟩⟩
  invFun p := ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val - p.2.val],by
    rw [pair_sum]
    simp
    omega⟩
  left_inv a := by
    ext i
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    dsimp at hj
    have heq_fin : ∀ {a b : ℕ} (x : Fin a) (y : Fin b), a = b → x.val = y.val → HEq x y := by
      rintro _ _ x y rfl h
      exact heq_of_eq (Fin.ext h)
    have e : j + (i-j) = i := by omega
    apply Sigma.ext
    · exact Fin.ext e
    · exact heq_fin _ _ (congrArg Nat.succ e) rfl

lemma dim (d : ℕ) : 2 * Module.finrank ℝ (space d) = (d+1)*(d+2) := by
  unfold space restrictTotalDegree
  erw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _),
    Nat.card_congr (triangle d),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih]
    ring


variable {d : ℕ} {S : Finset P}

def planeEval (S : Finset P) (d : ℕ) : space d →ₗ[ℝ] (↥S → ℝ) :=
  LinearMap.pi fun a => (aeval (atPt a.val) : Curve →ₐ[ℝ] ℝ).toLinearMap.comp
    (space d).subtype

lemma planeEval_val (F : space d) (a : ↥S) : planeEval S d F a = value F.val a.val := by
  simp only [planeEval,LinearMap.pi_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    AlgHom.toLinearMap_apply,aeval_eq_eval,value]

lemma isolate (S : Finset P) (p : ↥S) :
    ∃ f : Curve, f.totalDegree ≤ S.card ∧ value f p ≠ 0 ∧ ∀ q : ↥S, q ≠ p → value f q = 0 := by
  let i (q : P) : Fin 2 := if p.val.1 = q.1 then 1 else 0
  let L (q : P) : Curve := X (i q) - C (atPt q (i q))
  let f := ∏ q ∈ S.erase p.val, L q
  refine ⟨f,?_,?_,?_⟩
  · apply (totalDegree_finsetProd ..).trans
    refine (sum_le_sum (g := fun _ => (1:ℕ)) (fun q _ => ?_)).trans ?_
    · exact (totalDegree_sub ..).trans (by simp)
    simp
  · unfold value f
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro q h
    simp only [L,map_sub,eval_X,eval_C,sub_ne_zero]
    have ne : q ≠ p.val := (mem_erase.mp h).1
    unfold i
    split
    · next eq =>
      exact fun e => ne (Prod.ext eq.symm (Eq.symm e))
    next eq => exact eq
  · intro q h
    unfold value f
    rw [eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨(fun e => h (Subtype.ext e)),q.2⟩) (by simp [L])

lemma onto (h : S.card ≤ d) : Function.Surjective (planeEval S d) := by
  choose f deg good zero using isolate S
  intro t
  let g (p : ↥S) := C (t p / value (f p) p) * f p
  have b : (∑ p, g p).totalDegree ≤ d :=
    totalDegree_finsetSum_le (fun p _ => (totalDegree_mul ..).trans
      (by simpa using (deg p).trans h))
  refine ⟨⟨_,(mem_restrictTotalDegree ..).mpr b⟩,?_⟩
  ext q
  rw [planeEval_val]
  simp only [value,map_sum,g,map_mul,eval_C]
  rw [sum_eq_single_of_mem q (mem_univ _) (fun p _ ne => ?_)]
  · exact div_mul_cancel₀ _ (good q)
  exact mul_eq_zero_of_right _ (zero p q ne.symm)

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.dim
#print axioms OrchardRoots.Cross.onto
