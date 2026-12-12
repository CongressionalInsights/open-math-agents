import DenseRows

/-!
# A common neighboring column gives a ratio on the second side

If the ratio of two coefficients is fixed on each row, a single
common neighboring column suffices to recover the complementary
ratio on the remaining columns away from a single line.
-/

namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section
variable {ι I : Type} {x z : ι → P} {y : P} {s : ι → ℝ}

def mixes (φ : P → ℝ) : Prop :=
  ∀ a b p : P, ∀ t : ℝ, p = t • a + (1-t) • b → φ p = t * φ a + (1-t) * φ b

lemma Cell.interpolate (o : Cell x z y s) (i : ι) : y = s i • x i + (1-s i) • z i := by
  linear_combination (norm := module) -(o.on i).1

lemma Cell.distinctZ (o : Cell x z y s) : Function.Injective z := by
  intro i j e
  by_contra ne
  have a : wedge (x i-y) (z i-y) = 0 := o.on.col i
  rw [e,(o.on j).2,wedge_smul'] at a
  have b := (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr (o.nz j))
  exact o.sep i j ne (by rw [(o.on j).1,wedge_smul',b,mul_zero])

lemma Cell.separated (o : Cell x z y s) {i j : ι} (ne : i ≠ j) : x i ≠ z i := by
  intro e
  have h := (o.on i).1
  rw [e,sub_self,smul_zero] at h
  exact o.apart ne (e.trans (sub_eq_zero.mp h))

lemma Cell.equation (o : Cell x z y s) {i j : ι} {t : ℝ}
    (e : s i = t*s j) {φ : P → ℝ} (hf : mixes φ) :
    s j * (t * φ (x i) - φ (x j)) =
      (1-s j) * φ (z j) - (1-s i) * φ (z i) := by
  have a := hf _ _ _ _ (o.interpolate i)
  have b := hf _ _ _ _ (o.interpolate j)
  linear_combination b - a - φ (x i) * e

def axis (a b : P) (p : P) := wedge (a-p) (b-p)

lemma axis_mixes (a b : P) : mixes (axis a b) := by
  rintro u v _ t rfl
  simp only [axis,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma axis_left (a b : P) : axis a b a = 0 := by simp [axis,wedge]
lemma axis_right (a b : P) : axis a b b = 0 := by simp [axis,wedge]

variable {A : Finset P} {S : Finset I} {X Z : I → ι → P}
  {Y : I → P} {W : I → ι → ℝ} {n K k : ℕ}

lemma complement {i j : ι} (o : Table A S X Z Y W) (f : (ι → P) → ℝ)
    (e : ∀ a ∈ S, W a i = f (X a) * W a j)
    (b : ι → P) {a : I} (ha : a ∈ S)
    (other : ∃ t ∈ S, X t = X a ∧ Z t = b)
    (off : axis (b i) (b j) (Z a i) ≠ 0) :
    (1-W a i) = axis (b i) (b j) (Z a j) / axis (b i) (b j) (Z a i) * (1-W a j) := by
  obtain ⟨t,ht,xt,zt⟩ := other
  have h := (o.cell t ht).equation (e t ht) (axis_mixes (b i) (b j))
  rw [xt,zt,axis_left,axis_right,mul_zero,mul_zero,sub_zero] at h
  have d := (mul_eq_zero.mp h).resolve_left ((o.cell t ht).nz j)
  have r := (o.cell a ha).equation (e a ha) (axis_mixes (b i) (b j))
  rw [d,mul_zero] at r
  field_simp
  linear_combination r

def colCost (K : ℕ) := 2*(2*K)^2

lemma paired_ratios (o : Table A S X Z Y W) (hn : 0 < n) (an : A.card ≤ n)
    (cap : Capped A k) (big : colCost K * k ≤ n)
    (mass : n^2 ≤ K*S.card) (i j : ι) (ij : i ≠ j)
    (f : (ι → P) → ℝ) (e : ∀ a ∈ S, W a i = f (X a) * W a j) :
    ∃ T ⊆ S, n^2 ≤ colCost K * T.card ∧
      ∃ g : (ι → P) → ℝ, ∀ a ∈ T, 1-W a i = g (Z a) * (1-W a j) := by
  obtain ⟨b,hb,R,rs,rd,other⟩ := many_neighbors X Z (dense_nonempty hn mass)
    ((o.xn i).trans an) ((o.zn i).trans an) o.pair
  have dense := kept_size (C := K) hn (mass.trans (Nat.mul_le_mul_right _ (by omega))) rd
  have sep : b i ≠ b j := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact (o.cell t ht).distinctZ.ne ij
  let off := fun a => axis (b i) (b j) (Z a i) ≠ 0
  refine ⟨R.filter off,(filter_subset ..).trans rs,?_,
    fun w => axis (b i) (b j) (w j) / axis (b i) (b j) (w i),?_⟩
  · apply survive X off (((o.sub rs).xn i).trans an) dense
    intro w _
    apply le_trans _ big
    apply Nat.mul_le_mul_left
    let U := (sectionAt R X w).filter fun a => ¬ off a
    have h (a : I) (ha : a ∈ U) :
        a ∈ S ∧ X a = w ∧ wedge (b i-Z a i) (b j-Z a i) = 0 := by
      obtain ⟨hu,hv⟩ := mem_filter.mp ha
      exact ⟨rs (mem_filter.mp hu).1,(mem_filter.mp hu).2,not_ne_iff.mp hv⟩
    refine Homot.cap_image cap U (fun a => Z a i) ?_ (fun a ha => o.mz a (h a ha).1 i)
      (b i) (b j-b i) (fun a ha => det_line sep (h a ha).2.2)
    intro a ha c hc ez
    obtain ⟨as',ax,_⟩ := h a ha
    obtain ⟨cs,cx,_⟩ := h c hc
    exact o.pair a as' c cs (ax.trans cx.symm) (o.sameZ a as' c cs i ez)
  intro a ha
  obtain ⟨ar,axisNe⟩ := mem_filter.mp ha
  exact complement o f e b (rs ar) (other a ar) axisNe

end
end OrchardRoots.Motion
