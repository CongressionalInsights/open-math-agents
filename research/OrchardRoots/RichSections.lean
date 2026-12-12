import CurveBoxes

/-!
# Only linearly many rich sections of a Cartesian grid
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial Erdos101OrderedGrid Erdos101Parabola
open scoped Classical
noncomputable section


variable {d n t : ℕ} {f g : Curve} {U : Finset ℝ}

def gridGraph (U : Finset ℝ) (B : Finset P) := B.image (ranks U)

lemma on_grid {B : Finset P} (h : B ⊆ U ×ˢ U) :
    gridGraph U B ⊆ grid U.card := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨l,r⟩ := mem_product.mp (h ha)
  exact mem_product.mpr ⟨mem_range.mpr (rank_lt_card U l),mem_range.mpr (rank_lt_card U r)⟩

lemma nested (irr : Irreducible f) (df : f.totalDegree ≤ d) (dg : g.totalDegree ≤ d)
    {S : Finset Pos} (c : d^2 < S.card) (e : S ⊆ gridGraph U (sectionPts U f))
    (h : S ⊆ gridGraph U (sectionPts U g)) :
    sectionPts U f ⊆ sectionPts U g := by
  have dvd : f ∣ g := by
    by_contra bad
    let B := sectionPts U f ∩ sectionPts U g
    have le : S ⊆ gridGraph U B := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (e hp)
      obtain ⟨y,hy,eq⟩ := mem_image.mp (h hp)
      have same : y=x := ranks_inj U (mem_filter.mp hy).1 (mem_filter.mp hx).1 eq
      subst y
      exact mem_image.mpr ⟨_,mem_inter.mpr ⟨hx,hy⟩,rfl⟩
    have b : B.card ≤ f.totalDegree*g.totalDegree :=
      bezout irr bad (fun _ m => (mem_filter.mp (mem_inter.mp m).1).2)
        (fun _ m => (mem_filter.mp (mem_inter.mp m).2).2)
    rw [sq] at c
    exact c.not_ge ((card_le_card le).trans (card_image_le.trans (b.trans (Nat.mul_le_mul df dg))))
  obtain ⟨w,rfl⟩ := dvd
  intro p hp
  obtain ⟨m,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨m,(map_mul (eval (atPt p)) _ _).trans (mul_eq_zero_of_left hp _)⟩

def blockSize (d t : ℕ) := 4*t*(d^2+1)*boxCost d + 1

def sectionCost (d t : ℕ) := 8*t*blockSize d t^(2+2*(d^2+1))

def Section (U : Finset ℝ) (d : ℕ) (B : Finset P) : Prop :=
  ∃ f : Curve, Irreducible f ∧ f.totalDegree ≤ d ∧ B = sectionPts U f

lemma Section.inside {B : Finset P} (h : Section U d B) : B ⊆ U ×ˢ U := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact filter_subset ..

lemma Section.cost {B : Finset P} (h : Section U d B) : B.card ≤ d*U.card := by
  obtain ⟨f,hf,df,rfl⟩ := h
  apply le_trans _ ((grid_bound U hf.ne_zero).trans (Nat.mul_le_mul_right _ df))
  refine card_le_card_of_injOn atPt ?_ ?_
  · intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,e⟩
    intro i
    fin_cases i
    · exact (mem_product.mp m).1
    exact (mem_product.mp m).2
  intro a _ b _ e
  exact Prod.ext (congrFun e 0) (congrFun e 1)

/-- The bound counts distinct grid sections, so equations differing by
a scalar and repeated uses of the same graph are automatically identified. -/
theorem rich_sections (A : Finset (Finset P)) (size : U.card ≤ n) (big : blockSize d t ≤ n)
    (sec : ∀ B ∈ A, Section U d B) (rich : ∀ B ∈ A, n ≤ t * B.card) :
    A.card ≤ sectionCost d t * n := by
  have h := rich_components A (gridGraph U) (t := t) (r := d^2+1) (b := boxCost d) (M := 1)
    (show 0 < blockSize d t from Nat.succ_pos _) big (Nat.le_succ _)
  simp only [mul_one] at h
  apply h
  · intro B hb
    exact (on_grid (sec B hb).inside).trans <|
      product_subset_product (range_mono size) (range_mono size)
  · intro B hb
    obtain ⟨f,i,e,rfl⟩ := sec B hb
    exact (box_count i e U _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.div_le_div_right size) _))
  · intro B hb
    rw [gridGraph,card_image_of_injOn ((ranks_inj U).mono (coe_subset.mpr (sec B hb).inside))]
    exact rich B hb
  intro S hs
  apply card_le_one.mpr
  intro X hx Y hy
  obtain ⟨a,b⟩ := mem_filter.mp hx
  obtain ⟨c,e⟩ := mem_filter.mp hy
  obtain ⟨f,i,u,rfl⟩ := sec X a
  obtain ⟨g,j,v,rfl⟩ := sec Y c
  exact Subset.antisymm (nested i u v (by omega) b e) (nested j v u (by omega) e b)

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.rich_sections
