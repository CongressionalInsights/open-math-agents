import MarkedLifts
import SecantBound

/-!
# Spatial directions with a line cap

All three sets have at most n points, with at most k on any affine line.
A pair contributes if its nonzero difference is a scalar multiple of (1,d)
for one of the marked directions d. The same point may lie in both sets.

The bound is uniform over all three sets. The only geometric incidence
theorem imported here is the checked solution of Erdős 1069.
-/
namespace OrchardRoots.Spatial
open Finset
open scoped Classical

theorem mem_edges {P R : Finset Space} {D : Finset Plane} {p r : Space} :
    (p,r) ∈ edges P R D ↔ p ∈ P ∧ r ∈ R ∧
      ∃ d ∈ D, ∃ t : ℝ, t ≠ 0 ∧ p-r = t • lift d := by
  rw [edges,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨hp,hr⟩,h⟩
    exact ⟨hp,hr,dir p r,h.2,p.1-r.1,sub_ne_zero.mpr h.1,along h.1⟩
  · rintro ⟨hp,hr,d,hd,t,nt,eq⟩
    have fst : p.1-r.1 = t := by simpa [lift] using congrArg Prod.fst eq
    have snd : p.2-r.2 = t • d := congrArg Prod.snd eq
    have e : dir p r = d := by rw [dir,fst,snd,inv_smul_smul₀ nt]
    exact ⟨⟨hp,hr⟩,sub_ne_zero.mp (fst ▸ nt),e.symm ▸ hd⟩

theorem direction_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 :=
  direction_bound_of_secants dual_bound k C hk hc

theorem direction_little_o (k : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k →
      ((edges P R D).card : ℝ) < ε * (n : ℝ)^2 := by
  obtain ⟨C,hc⟩ := exists_nat_gt ε⁻¹
  have pos : (0:ℝ) < C := (inv_pos.mpr he).trans hc
  obtain ⟨N,hN⟩ := direction_sparse k C hk (by exact_mod_cast pos)
  refine ⟨N,?_⟩
  intro n hn P R D pn rn dn cp cr cd
  have h := hN n hn P R D pn rn dn cp cr cd
  have s : (1:ℝ) ≤ C*ε := by
    rw [← div_le_iff₀ he,one_div]
    exact hc.le
  apply lt_of_mul_lt_mul_left (a := (C:ℝ)) _ pos.le
  calc
    _ < (n:ℝ)^2 := by exact_mod_cast h
    _ ≤ _ := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) s

/-- Apply the estimate directly to the original planar points.
The independent weights on the two endpoint roles may be chosen
after seeing the full point set. No regularity is assumed. -/
theorem agreement_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ s t : Plane → ℝ, (∀ x ∈ A, s x ≠ 0) → (∀ x ∈ A, t x ≠ 0) →
      C*(agreements A s t).card < n^2 := by
  obtain ⟨N,hN⟩ := direction_sparse k C hk hc
  refine ⟨N,?_⟩
  intro n hn A an cap s t ns nt
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (agreement_bound ns nt))
    (hN n hn _ _ _ (card_image_le.trans an) (card_image_le.trans an) an
      (lift_cap hk cap ns) (lift_cap hk cap nt) cap)

/-- One assigned ratio per endpoint pair. Unused cells may be set to 1. -/
noncomputable def pairsWithRatio (A : Finset Plane) (r : Plane → Plane → ℝ) :=
  (A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧
    ∃ y ∈ A, p.1-y = r p.1 p.2 • (p.2-y)

noncomputable def balanced (A : Finset Plane) (r : Plane → Plane → ℝ) (a b : Plane) :=
  (pairsWithRatio A r).filter fun p =>
    r p.1 p.2 * r a b = r p.1 b * r a p.2

/-- Fix the opposite corner. Its row and column need not themselves
be realized by marked triples. -/
lemma balanced_subset {A : Finset Plane} {r : Plane → Plane → ℝ}
    (nz : ∀ x ∈ A, ∀ z ∈ A, r x z ≠ 0) {a b : Plane} (hb : b ∈ A) :
    balanced A r a b ⊆ agreements A (fun x => r a b / r x b) (r a) := by
  intro p hp
  obtain ⟨m,h⟩ := mem_filter.mp hp
  obtain ⟨xz,ne,y,hy,e⟩ := mem_filter.mp m
  have u := nz _ (mem_product.mp xz).1 _ hb
  have eq : r a b / r p.1 b * r p.1 p.2 = r a p.2 := by
    field_simp
    nlinarith only [h]
  exact mem_filter.mpr ⟨xz,ne,y,hy,by rw [e,← mul_smul,eq]⟩

/-- Uniformly over every nonzero matrix of assigned ratios, the
number of balanced rectangles with a marked completion at one corner
is o(n⁴). This also bounds rectangles with all four corners realized. -/
theorem rectangle_sparse (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ r : Plane → Plane → ℝ, (∀ x ∈ A, ∀ z ∈ A, r x z ≠ 0) →
      C*(∑ x ∈ A ×ˢ A, (balanced A r x.1 x.2).card) < n^4 := by
  obtain ⟨N,hN⟩ := agreement_sparse k C hk hc
  refine ⟨N+1,?_⟩
  intro n hn A an cap r nz
  have pos : 0 < n := by omega
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e]; positivity
  rw [mul_sum]
  calc
    _ < ∑ _ ∈ A ×ˢ A, n^2 := by
      apply sum_lt_sum_of_nonempty (ne.product ne)
      intro x hx
      obtain ⟨ha,hb⟩ := mem_product.mp hx
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (balanced_subset nz hb)))
        (hN n (by omega) A an cap _ _ (fun y hy => div_ne_zero (nz _ ha _ hb) (nz _ hy _ hb))
          (nz _ ha))
    _ = A.card*A.card*n^2 := by rw [sum_const,card_product,Nat.nsmul_eq_mul]
    _ ≤ n*n*n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul an an)
    _ = _ := by ring

end OrchardRoots.Spatial

#print axioms OrchardRoots.Products.growth
#print axioms OrchardRoots.Homot.small_quotient
#print axioms OrchardRoots.Homot.rich_sparse
#print axioms OrchardRoots.Homot.incidence_sparse
#print axioms OrchardRoots.Spatial.sync
#print axioms OrchardRoots.Spatial.mem_edges
#print axioms OrchardRoots.Spatial.direction_sparse
#print axioms OrchardRoots.Spatial.direction_little_o

#print axioms OrchardRoots.Spatial.agreement_sparse
#print axioms OrchardRoots.Spatial.rectangle_sparse
