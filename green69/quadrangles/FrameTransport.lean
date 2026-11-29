import Quadrangle

/-! The quadrangle criterion in the actual ambient coordinates, after any
invertible homogeneous change of frame for which all ten marks are finite. -/
namespace Green69Quadrangle
open Matrix MvPolynomial Finset
open scoped Matrix Classical

private theorem degree_subst (k : Fin 2 → P) (hk : ∀ i, (k i).totalDegree ≤ 1) (F : P) :
    (eval₂Hom C k F).totalDegree ≤ F.totalDegree := by
  change (eval₂ C k F).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro s hs
  refine (totalDegree_mul ..).trans ?_
  simp only [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd s.support (fun i => k i ^ s i)).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i hi
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (s i) (hk i))

noncomputable def project (M : Matrix (Fin 3) (Fin 3) ℝ) (v : V) : ℝ × ℝ :=
  ((M *ᵥ v) 0 / (M *ᵥ v) 2, (M *ᵥ v) 1 / (M *ᵥ v) 2)

private noncomputable def rowPoly (N : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 2) : P :=
  C (N i.castSucc 0)*X 0 + C (N i.castSucc 1)*X 1 + C (N i.castSucc 2)

private theorem row_degree (N : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 2) : (rowPoly N i).totalDegree ≤ 1 := by
  have lin (r : ℝ) (j : Fin 2) : (C r * X j : P).totalDegree ≤ 1 :=
    (totalDegree_mul ..).trans (by simp)
  exact (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le (lin ..) (lin ..))) (by simp))

private theorem chart_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (v : V) :
    chart (M 2 0) (M 2 1) (M 2 2) v = (M *ᵥ v) 2 := by
  simp [chart,Matrix.mulVec,dotProduct,Fin.sum_univ_three,add_assoc]

private theorem eval_row (M N : Matrix (Fin 3) (Fin 3) ℝ) (hinv : N*M = 1)
    (v : V) (hn : (M *ᵥ v) 2 ≠ 0) (i : Fin 2) :
    eval ![(project M v).1,(project M v).2] (rowPoly N i) =
      v i.castSucc / (M *ᵥ v) 2 := by
  have h : N *ᵥ (M *ᵥ v) = v := by rw [mulVec_mulVec,hinv,one_mulVec]
  have hi := congrFun h i.castSucc
  change (N i.castSucc ⬝ᵥ (M *ᵥ v)) = _ at hi
  rw [dotProduct,Fin.sum_univ_three] at hi
  simp [rowPoly,project]
  field_simp
  linarith only [hi]

/-- The output is Green's actual ten-point predicate on a subset of A in its
given axes. The frame matrix may mix the two affine coordinates and the
homogeneous coordinate. -/
theorem ten_in_given_frame (A : Finset (ℝ × ℝ)) (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (hinv : N*M = 1) (t u v r s h : ℝ)
    (finite : ∀ i, (M *ᵥ marks t u v r s h i) 2 ≠ 0)
    (inj : Function.Injective fun i => project M (marks t u v r s h i))
    (memA : ∀ i, project M (marks t u v r s h i) ∈ A)
    (con : ∃ z ≠ 0, (connectors t u v r s h) *ᵥ z = 0) :
    ∃ S ⊆ A, S.card = 10 ∧ Green69.OnCubic S := by
  let pts := marks t u v r s h
  let a := M 2 0
  let b := M 2 1
  let d := M 2 2
  have hb : b ≠ 0 := by simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,marks,b] using finite 1
  have hd : d ≠ 0 := by simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,marks,d] using finite 2
  obtain ⟨F,hF,deg,van⟩ := onCubic_of_concurrent a b d t u v r s h hb hd
    (fun i => by rw [chart_eq]; exact finite i) con
  let H := eval₂Hom C (rowPoly N) F
  have ev (w : V) (hw : (M *ᵥ w) 2 ≠ 0) :
      eval ![(project M w).1,(project M w).2] H =
        eval ![w 0/(M *ᵥ w) 2,w 1/(M *ᵥ w) 2] F := by
    change (eval ![(project M w).1,(project M w).2]) (eval₂Hom C (rowPoly N) F) = _
    rw [eval₂Hom_C_eq_bind₁]
    change aeval _ (bind₁ _ F) = aeval _ F
    rw [aeval_bind₁]
    congr 2
    funext i
    fin_cases i <;> exact eval_row M N hinv w hw _
  refine ⟨univ.image (fun i => project M (pts i)),?_,?_,H,?_,
    (degree_subst _ (row_degree N) F).trans deg,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact memA i
  · rw [card_image_of_injective _ inj]; simp
  · intro hz
    apply hF
    apply MvPolynomial.funext
    intro y
    let w : V := ![y 0,y 1,(1-a*y 0-b*y 1)/d]
    have hw : (M *ᵥ w) 2 = 1 := by
      rw [← chart_eq]; change a*y 0+b*y 1+d*((1-a*y 0-b*y 1)/d)=1
      field_simp
      ring
    have he := ev w (by rw [hw]; norm_num)
    rw [hz,map_zero,hw] at he
    have hy : ![y 0,y 1] = y := by ext i; fin_cases i <;> rfl
    simpa [w,hy] using he.symm
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [ev _ (finite i)]
    have he := van (affinePt a b d (pts i)) (mem_image_of_mem _ (mem_univ i))
    simpa only [affinePt,chart_eq,a,b,d] using he

end Green69Quadrangle
#print axioms Green69Quadrangle.ten_in_given_frame
