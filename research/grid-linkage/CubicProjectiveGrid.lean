import CubicGridColumns

namespace CubicProjectiveGrid

open CubicExchange CubicGridColumns Matrix
open scoped Matrix

abbrev V := Fin 3 → ℝ
abbrev Form := CubicExchange.Cubic ℝ

def triple (v : V) : Triple ℝ := ⟨v 0,v 1,v 2⟩

private def axpyT (t : ℝ) (a b : Triple ℝ) : Triple ℝ :=
  ⟨t*a.x+b.x,t*a.y+b.y,t*a.z+b.z⟩

private def axpy (t : ℝ) (f g : Form) : Form :=
  ⟨t*f.lead+g.lead,axpyT t f.xRow g.xRow,axpyT t f.yRow g.yRow,
    axpyT t f.mixed g.mixed⟩

private theorem eval_axpy (t : ℝ) (f g : Form) (p : Triple ℝ) :
    eval (axpy t f g) p = t*eval f p+eval g p := by
  unfold axpy axpyT eval binary linear
  dsimp
  ring

private def zeroForm : Form := ⟨0,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩

/-- Substitute three linear forms for the original coordinates, using the
ten degree-three monomials of the input. -/
noncomputable def substitute (h : Form) (x y z : Triple ℝ) : Form :=
  axpy h.lead (productCubic z z z) <|
  axpy h.xRow.x (productCubic x z z) <|
  axpy h.xRow.y (productCubic x x z) <|
  axpy h.xRow.z (productCubic x x x) <|
  axpy h.yRow.x (productCubic y z z) <|
  axpy h.yRow.y (productCubic y y z) <|
  axpy h.yRow.z (productCubic y y y) <|
  axpy h.mixed.x (productCubic x y x) <|
  axpy h.mixed.y (productCubic x y y) <|
  axpy h.mixed.z (productCubic x y z) zeroForm

theorem eval_substitute (h : Form) (x y z p : Triple ℝ) :
    eval (substitute h x y z) p =
    eval h ⟨linear x p,linear y p,linear z p⟩ := by
  simp only [substitute, eval_axpy, eval_product]
  unfold eval binary zeroForm linear
  dsimp
  ring

private theorem dot_triple (a b : V) : linear (triple a) (triple b) = a ⬝ᵥ b := by
  simp [linear,triple,dotProduct,Fin.sum_univ_three,add_assoc]

noncomputable def pullback (h : Form) (F : V →ₗ[ℝ] V) : Form :=
  substitute h (triple (F.toMatrix' 0)) (triple (F.toMatrix' 1)) (triple (F.toMatrix' 2))

theorem eval_pullback (h : Form) (F : V →ₗ[ℝ] V) (v : V) :
    eval (pullback h F) (triple v) = eval h (triple (F v)) := by
  rw [pullback, eval_substitute]
  simp only [dot_triple]
  have eq (i : Fin 3) : (F.toMatrix' i) ⬝ᵥ v = F v i :=
    congrFun (F.toMatrix'_mulVec v) i
  simp [eq,triple]

/-- Two projectively distinct points in the kernel of a nonzero projective
line equation span that entire kernel. -/
theorem points_span_line (l : V →ₗ[ℝ] ℝ) (hl : l ≠ 0) (p q : V)
    (hi : LinearIndependent ℝ ![p,q]) (hp : l p = 0) (hq : l q = 0) :
    Submodule.span ℝ ({p,q} : Set V) = l.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    intro x hx
    rcases hx with rfl | hq'
    · exact hp
    · exact (Set.mem_singleton_iff.mp hq') ▸ hq
  · have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    have hspan := finrank_span_eq_card hi
    rw [Matrix.range_cons_cons_empty] at hspan
    simp only [Fintype.card_fin] at hspan
    have hd : Module.finrank ℝ V = 3 := by simp [V]
    rw [hd] at h
    omega

theorem line_combination (l : V →ₗ[ℝ] ℝ) (hl : l ≠ 0) (p q w : V)
    (hi : LinearIndependent ℝ ![p,q]) (hp : l p = 0) (hq : l q = 0)
    (hw : l w = 0) : ∃ a b : ℝ, a • p + b • q = w := by
  apply Submodule.mem_span_pair.mp
  rw [points_span_line l hl p q hi hp hq]
  exact hw

private theorem apart_scaled (T : V ≃ₗ[ℝ] V) (p q : V)
    (hi : LinearIndependent ℝ ![p,q]) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    apart (triple (a • T p)) (triple (b • T q)) := by
  have hm := (hi.map' T.toLinearMap T.ker).units_smul ![Units.mk0 a ha,Units.mk0 b hb]
  have he : LinearIndependent ℝ ![a • T p,b • T q] := by
    have eq : (![Units.mk0 a ha,Units.mk0 b hb] • (T.toLinearMap ∘ ![p,q])) =
        ![a • T p,b • T q] := by
      funext i
      fin_cases i <;> rfl
    rwa [eq] at hm
  have hn := crossProduct_ne_zero_iff_linearIndependent.mpr he
  contrapose! hn
  simp only [apart,triple,not_or,not_not] at hn
  simp only [Pi.smul_apply,smul_eq_mul] at hn
  rw [cross_apply]
  ext i
  fin_cases i <;> simp [hn.1,hn.2.1,hn.2.2]

private theorem eval_scale (h : Form) (a : ℝ) (v : V) :
    eval h (triple (a • v)) = a^3 * eval h (triple v) := by
  simp [eval,binary,linear,triple]
  ring

private theorem rows_separate (f g : V →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f.ker ≠ g.ker) (p q : V) (ind : LinearIndependent ℝ ![p,q])
    (gp : g p = 0) (gq : g q = 0) (fq : f q = 0) : f p ≠ 0 := by
  intro fp
  exact hfg ((points_span_line f hf p q ind fp fq).symm.trans
    (points_span_line g hg p q ind gp gq))

private theorem triple_combination (a b : ℝ) (p q : V) :
    triple (a • p + b • q) = combination a b (triple p) (triple q) := rfl

private theorem lin_comb (l p q : Triple ℝ) (a b : ℝ) :
    linear l (combination a b p q) = a*linear l p + b*linear l q := by
  unfold linear combination
  ring

/-- A real 3-by-3 grid in arbitrary homogeneous coordinates. Rows and columns
are nonzero linear equations, with distinct row and column kernels. Point
representatives are pairwise projectively distinct. The only cubic hypotheses
are its eight evaluations away from (2,2). -/
theorem projective_ninth (h : Form) (row col : Fin 3 → V →ₗ[ℝ] ℝ)
    (P : Fin 3 → Fin 3 → V)
    (hr : ∀ i, row i ≠ 0) (hc : ∀ j, col j ≠ 0)
    (hrc : ∀ i j, (row i).ker ≠ (col j).ker)
    (ir : ∀ i j, row i (P i j) = 0) (ic : ∀ i j, col j (P i j) = 0)
    (hd : ∀ i j k l : Fin 3, (i,j) ≠ (k,l) → LinearIndependent ℝ ![P i j,P k l])
    (eight : ∀ i j : Fin 3, (i,j) ≠ (2,2) → eval h (triple (P i j)) = 0) :
    eval h (triple (P 2 2)) = 0 := by
  let dual := dotProductEquiv ℝ (Fin 3)
  let l := dual.symm (row 1)
  let m := dual.symm (row 0)
  have dl (v : V) : l ⬝ᵥ v = row 1 v := LinearMap.congr_fun (dual.apply_symm_apply _) v
  have dm (v : V) : m ⬝ᵥ v = row 0 v := LinearMap.congr_fun (dual.apply_symm_apply _) v
  have sep (i k j : Fin 3) (hik : i ≠ k) : row k (P i j) ≠ 0 := by
    apply rows_separate _ _ (hr k) (hc j) (hrc k j) _ _
      (hd i j k j (by simpa using hik)) (ic i j) (ic k j) (ir k j)
  have hlm : LinearIndependent ℝ ![l,m] := by
    apply LinearIndependent.pair_iff.mpr
    intro a b hab
    have atp (v : V) : a*row 1 v + b*row 0 v = 0 := by
      rw [← dl,← dm,← smul_eq_mul a,← smul_eq_mul b,← smul_dotProduct,
        ← smul_dotProduct,← add_dotProduct,hab,zero_dotProduct]
    have hp := atp (P 0 0)
    have hq := atp (P 1 0)
    rw [ir 0 0,mul_zero,add_zero] at hp
    rw [ir 1 0,mul_zero,zero_add] at hq
    exact ⟨(mul_eq_zero.mp hp).resolve_right (sep 0 1 0 (by decide)),
      (mul_eq_zero.mp hq).resolve_right (sep 1 0 0 (by decide))⟩
  obtain ⟨T,hT⟩ := row_chart l m hlm
  let v (i j : Fin 3) := T (P i j)
  have vx (j : Fin 3) : v 0 j 0 ≠ 0 := by
    rw [show v 0 j 0 = row 1 (P 0 j) from ((hT _).1.trans (dl _))]
    exact sep 0 1 j (by decide)
  have vy (j : Fin 3) : v 1 j 1 ≠ 0 := by
    rw [show v 1 j 1 = row 0 (P 1 j) from ((hT _).2.trans (dm _))]
    exact sep 1 0 j (by decide)
  have y0 (j : Fin 3) : v 0 j 1 = 0 := ((hT _).2.trans (dm _)).trans (ir 0 j)
  have x0 (j : Fin 3) : v 1 j 0 = 0 := ((hT _).1.trans (dl _)).trans (ir 1 j)
  -- Reconstruct the image column from its two chart intersections.
  let c (j : Fin 3) : Triple ℝ :=
    ⟨-(v 0 j 0)⁻¹ * v 0 j 2, -(v 1 j 1)⁻¹ * v 1 j 2, 1⟩
  have canonX (j : Fin 3) : onX (c j) = triple ((v 0 j 0)⁻¹ • v 0 j) := by
    simp [onX,c,triple,y0,vx]
  have canonY (j : Fin 3) : onY (c j) = triple ((v 1 j 1)⁻¹ • v 1 j) := by
    simp [onY,c,triple,x0,vy]
  have incidence (j : Fin 3) : linear (c j) (triple (v 2 j)) = 0 := by
    obtain ⟨a,b,eq⟩ := line_combination _ (hc j) _ _ _ (hd 0 j 1 j (by simp))
      (ic 0 j) (ic 1 j) (ic 2 j)
    have transport : v 2 j = a • v 0 j + b • v 1 j := by simp [v,← eq]
    rw [transport,triple_combination,lin_comb]
    simp [linear,c,triple,y0,x0]
    field_simp [vx j,vy j]
    ring
  let f := pullback h T.symm.toLinearMap
  have hf (i j : Fin 3) : eval f (triple (v i j)) = eval h (triple (P i j)) := by
    simp [f,v,eval_pullback]
  have diff (i j k l : Fin 3) (hn : (i,j) ≠ (k,l)) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
      apart (triple (a • v i j)) (triple (b • v k l)) :=
    apart_scaled T _ _ (hd i j k l hn) ha hb
  have cx (j : Fin 3) : apart (onX (c j)) (onY (c j)) := by
    rw [canonX,canonY]
    exact diff _ _ _ _ (by simp) _ _ (inv_ne_zero (vx j)) (inv_ne_zero (vy j))
  have xx (j k : Fin 3) (ne : j ≠ k) : apart (onX (c j)) (onX (c k)) := by
    rw [canonX,canonX]
    exact diff _ _ _ _ (by simpa using ne) _ _ (inv_ne_zero (vx j)) (inv_ne_zero (vx k))
  have yy (j k : Fin 3) (ne : j ≠ k) : apart (onY (c j)) (onY (c k)) := by
    rw [canonY,canonY]
    exact diff _ _ _ _ (by simpa using ne) _ _ (inv_ne_zero (vy j)) (inv_ne_zero (vy k))
  have third (j : Fin 3) :
      apart (triple (v 2 j)) (onX (c j)) ∧ apart (triple (v 2 j)) (onY (c j)) := by
    rw [canonX,canonY]
    constructor
    · simpa using diff 2 j 0 j (by simp) 1 _ one_ne_zero (inv_ne_zero (vx j))
    · simpa using diff 2 j 1 j (by simp) 1 _ one_ne_zero (inv_ne_zero (vy j))
  have full (j : Fin 3) : eval f (onX (c j)) = 0 ∧ eval f (onY (c j)) = 0 := by
    rw [canonX,canonY,eval_scale,eval_scale,hf,hf,eight 0 j (by simp),eight 1 j (by simp)]
    simp
  obtain ⟨a,b,eq⟩ := line_combination _ (hr 2) _ _ _ (hd 2 0 2 1 (by decide))
    (ir 2 0) (ir 2 1) (ir 2 2)
  have last : triple (v 2 2) = combination a b (triple (v 2 0)) (triple (v 2 1)) := by
    rw [← triple_combination]
    simp [v,← eq]
  rw [← hf,last]
  apply columns_ninth f (c 0) (c 1) (c 2)
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl <;> apply cx
  · simp [List.pairwise_cons,xx]
  · simp [List.pairwise_cons,yy]
  · intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl <;> apply full
  · exact incidence 0
  · exact incidence 1
  · rw [← last]
    exact incidence 2
  · exact third 0
  · exact third 1
  · rw [hf]; exact eight 2 0 (by decide)
  · rw [hf]; exact eight 2 1 (by decide)

end CubicProjectiveGrid
