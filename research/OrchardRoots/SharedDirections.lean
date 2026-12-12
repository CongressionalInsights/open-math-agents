import TriangleLists

/-!
# Counting common neighbors of two spatial input points
-/
namespace OrchardRoots.Spatial
open Finset Products
open scoped Classical
noncomputable section

def neighbors (R : Finset Space) (D : Finset Plane) (p : Space) :=
  R.filter fun r => valid D p r

def common (R : Finset Space) (D : Finset Plane) (p q : Space) :=
  neighbors R D p ∩ neighbors R D q

def edges (P R : Finset Space) (D : Finset Plane) :=
  (P ×ˢ R).filter fun x => valid D x.1 x.2

lemma mem_common {R : Finset Space} {D : Finset Plane} {p q r : Space} :
    r ∈ common R D p q ↔ r ∈ R ∧ valid D p r ∧ valid D q r := by
  simp only [common,neighbors,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

lemma collinear_exception {R : Finset Space} {D : Finset Plane} {k : ℕ} (cap : Capped R k)
    {p q : Space} (pq : p ≠ q) :
    ((common R D p q).filter fun r => dir p r = dir q r).card ≤ k := by
  apply cap _ (fun _ h => (mem_common.mp (mem_filter.mp h).1).1) p (p-q)
  intro r hr
  obtain ⟨m,e⟩ := mem_filter.mp hr
  obtain ⟨_,hp,hq⟩ := mem_common.mp m
  let u := p.1-r.1
  let v := q.1-r.1
  have a : p-r = u • lift (dir p r) := along hp.1
  have b : q-r = v • lift (dir p r) := by rw [e]; exact along hq.1
  have z : p-q = (u-v) • lift (dir p r) := by
    rw [sub_smul,← a,← b]
    module
  have uv : u-v ≠ 0 := by
    intro h
    apply pq
    rw [h,zero_smul] at z
    exact sub_eq_zero.mp z
  refine ⟨-(u/(u-v)),?_⟩
  rw [z,neg_smul,← mul_smul,div_mul_cancel₀ _ uv,← a]
  module

lemma same_secant {R : Finset Space} {D : Finset Plane} {k : ℕ} (cr : Capped R k)
    (cd : Capped D k) (p : Space) (z : Plane) :
    (R.filter fun r => valid D p r ∧ Through z (dir p r)).card ≤ k^2 := by
  let X := R.filter fun r => valid D p r ∧ Through z (dir p r)
  rw [sq]
  have le : (X.image (dir p)).card ≤ k := by
    refine cd _ (image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2.1.2)) _ _
      (through_line (z:=z) ?_)
    intro x hx
    obtain ⟨r,h,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp h).2.2
  refine (card_le_mul_card_image X k (f := dir p) ?_).trans (Nat.mul_le_mul_left k le)
  intro d _
  apply fixed_start cr (Subset.trans (filter_subset ..) (filter_subset ..)) p d
  exact fun _ h => ⟨(mem_filter.mp (mem_filter.mp h).1).2.1.1,(mem_filter.mp h).2⟩

lemma local_bound {R : Finset Space} {D : Finset Plane} {k n B : ℕ} (cr : Capped R k)
    (cd : Capped D k) (sep : separated D) (rn : R.card ≤ n) (p q : Space) :
    B*(common R D p q).card ≤
      B*(R.filter (active D n B p q)).card + (B*k+n*k^2) + (if p=q then B*n else 0) := by
  by_cases eq : p = q
  · rw [if_pos eq]
    exact le_add_left (Nat.mul_le_mul_left _
      ((card_le_card (show common R D p q ⊆ R from fun _ h => (mem_common.mp h).1)).trans rn))
  rw [if_neg eq,add_zero]
  let T := (common R D p q).filter fun r => dir p r = dir q r
  let F := R.filter (active D n B p q)
  let E := (common R D p q).filter fun r => dir p r ≠ dir q r
  have a : T.card ≤ k := collinear_exception cr eq
  have z : (common R D p q).card ≤ T.card+E.card := by
    refine (card_le_card (t := T ∪ E) ?_).trans (card_union_le ..)
    intro r hr
    by_cases e : dir p r = dir q r
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,e⟩)
  have b : B*E.card ≤ B*F.card+n*k^2 := by
    by_cases big : n ≤ B*(pencil D p q).card
    · refine le_add_right (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨rm,hp,hq⟩ := mem_common.mp m
      exact mem_filter.mpr ⟨rm,hp,hq,h,big⟩
    let C := fun z => R.filter fun r => valid D p r ∧ Through z (dir p r)
    have inc : E ⊆ (pencil D p q).biUnion C := by
      intro r hr
      obtain ⟨m,h⟩ := mem_filter.mp hr
      obtain ⟨rm,hp,hq⟩ := mem_common.mp m
      exact mem_biUnion.mpr ⟨_,sec_pencil sep hp hq h,mem_filter.mpr ⟨rm,hp,first ..⟩⟩
    have sz : E.card ≤ (pencil D p q).card*k^2 := by
      refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
      simpa only [sum_const,Nat.nsmul_eq_mul] using
        sum_le_sum (s := pencil D p q) (fun s _ => same_secant cr cd p s)
    apply le_add_left
    exact (Nat.mul_le_mul_left _ sz).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (lt_of_not_ge big).le)
  change B*(common R D p q).card ≤ B*F.card + (B*k+n*k^2)
  have w := Nat.mul_le_mul_left B (z.trans (Nat.add_le_add_right a E.card))
  rw [mul_add] at w
  omega

lemma common_bound {P R : Finset Space} {D : Finset Plane} {k n B : ℕ} (cr : Capped R k)
    (cd : Capped D k) (sep : separated D) (pn : P.card ≤ n) (rn : R.card ≤ n) :
    B*(∑ p ∈ P, ∑ q ∈ P, (common R D p q).card) ≤
      B*(∑ x ∈ P ×ˢ R, (options D n B P x).card) + B*(k+1)*n^2 + k^2*n^3 := by
  have main : (∑ p ∈ P, ∑ q ∈ P, (R.filter (active D n B p q)).card) =
      ∑ x ∈ P ×ˢ R, (options D n B P x).card := by
    rw [sum_product]
    exact sum_congr rfl fun p _ => sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := P) (t := R) (active D n B p)
  have eqn : (∑ p ∈ P, ∑ q ∈ P, if p=q then B*n else 0) = P.card*(B*n) := by
    simp
  have le := sum_le_sum (s := P) (fun p _ => sum_le_sum (s := P)
    (fun q _ => local_bound (B:=B) cr cd sep rn p q))
  simp only [sum_add_distrib,← mul_sum,main,eqn] at le
  refine le.trans ?_
  simp only [sum_const,Nat.nsmul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (B*k+n*k^2) (Nat.mul_le_mul pn pn),
    Nat.mul_le_mul_right (B*n) pn]

lemma energy (P R : Finset Space) (D : Finset Plane) :
    (edges P R D).card^2 ≤ R.card * ∑ p ∈ P, ∑ q ∈ P, (common R D p q).card := by
  have e : (edges P R D).card = ∑ p ∈ P, (neighbors R D p).card := by
    simp only [edges,neighbors,card_filter,sum_product]
  rw [e]
  exact overlap_sq P R _ (fun _ _ => filter_subset ..)

end
end OrchardRoots.Spatial
