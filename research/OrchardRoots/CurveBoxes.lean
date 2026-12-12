import PlaneBezout
import ExternalSecants

/-!
# Rank boxes visited by a single irreducible plane curve

Uses the ordered-grid count and polynomial sign branches of @ubuwaits.
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial Erdos101OrderedGrid Erdos101Parabola Erdos101SecantOrder Erdos101SecantCuts Erdos101SecantBlocks Erdos101SecantPolynomials
open scoped Classical
noncomputable section


variable {d n : ℕ} {f : Curve} {U : Finset ℝ}

def sectionPts (U : Finset ℝ) (f : Curve) :=
  (U ×ˢ U).filter fun p => value f p = 0

lemma whole_column (irr : Irreducible f) {x : ℝ} (all : ∀ y, value f (x,y) = 0) :
    ∀ p : P, value f p = 0 → p.1 = x := by
  let g : Curve := X 0 - C x
  have e (p : P) : value g p = p.1-x := by
    simp [g,value,atPt]
  have h : f ∣ g := by
    by_contra no
    let m := f.totalDegree*g.totalDegree
    let b := fun i : Fin (m+1) => (x,(i.val:ℝ))
    let S := univ.image b
    have card : S.card = m+1 := by
      have inj : Function.Injective b := by
        intro i j e
        exact Fin.ext (by exact_mod_cast (Prod.mk.inj e).2)
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have a : S.card ≤ m := by
      apply bezout irr no
      · intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact all _
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      rw [e]
      exact sub_self _
    omega
  intro p hp
  obtain ⟨w,hw⟩ := h
  apply sub_eq_zero.mp
  rw [← e,hw]
  exact (map_mul (eval (atPt p)) _ _).trans (mul_eq_zero_of_left hp _)

def boxCost (d : ℕ) := Fintype.card (Fin (d+1) → SignType) * (2*((d+1)*d+2)) + 1

lemma box_count (irr : Irreducible f) (deg : f.totalDegree ≤ d) (U : Finset ℝ)
    (k : ℕ) : (occupied ((sectionPts U f).image (ranks U)) k).card ≤
      boxCost d * (U.card/k+1) := by
  by_cases vert : ∃ x, ∀ y, value f (x,y) = 0
  · obtain ⟨x,hx⟩ := vert
    have sub : occupied ((sectionPts U f).image (ranks U)) k ⊆
        {Erdos101Parabola.rank U x / k} ×ˢ range (U.card/k+1) := by
      intro c hc
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨m,e⟩ := mem_filter.mp hp
      have a := whole_column irr hx p e
      have b := rank_lt_card U (mem_product.mp m).2
      refine mem_product.mpr ⟨mem_singleton.mpr ?_,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right b.le))⟩
      exact congrArg (fun z => Erdos101Parabola.rank U z / k) a
    apply (card_le_card sub).trans
    rw [card_product,card_singleton,card_range]
    exact Nat.mul_le_mul_right _ (by unfold boxCost;omega)
  let B := Erdos101SecantCoordinates.subst f d input output (scalar 1)
  have bd : Box d B := by
    simpa [B] using Erdos101SecantCoordinates.subst_box deg box_input box_output
      ((box_scalar 1).mono (show 0 ≤ 1 from by decide))
  have same (x y : ℝ) : (specialize B x).eval y = value f (x,y) := by
    change evalAt x y B = _
    simpa only [one_pow,one_mul,B,Erdos101SecantCoordinates.value,Motion.value,atPt] using Erdos101SecantCoordinates.subst_value deg x y 1
      (x,y) input output (scalar 1) (by simp) (by simp) (by simp)
  have hits : ∀ p ∈ sectionPts U f, ∃ i, Branch (specialize B) d i p.1 p.2 := by
    intro p hp
    refine ⟨code d _ p.2,?_,(same p.1 p.2).trans (mem_filter.mp hp).2,rfl⟩
    intro h
    apply vert
    exact ⟨p.1,fun y => by rw [← same,h,Polynomial.eval_zero]⟩
  exact (colored_occupied _ (polynomial_pulls B bd) U _ (filter_subset ..) hits k).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.box_count
