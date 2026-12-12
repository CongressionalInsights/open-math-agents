import SameTriples
import FewSecants

/-!
# Uniformly few full triples based at actual four-point lines
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R1 (four_points)

abbrev GroundLine := AffineSubspace ℝ ℝ²

def parent (t : Triple) : GroundLine := line[ℝ,chart.symm t.1,chart.symm t.2.1]

/-- Only the first two points have to come from the four-point line. -/
def Fourth (S : Finset ℝ²) (t : Triple) :=
  chart.symm t.1 ∈ S ∧ chart.symm t.2.1 ∈ S ∧
  parent t ∈ linesWithPointsFor 4 (S : Set ℝ²)

variable {S : Finset ℝ²} {A : Finset P} {k : ℕ} {L : Latin} {B : Finset Triple}

lemma back (p : P) : (fun i => (chart.symm p) i) = atPt p := by
  rw [← coordinates (chart.symm p),chart.apply_symm_apply]
  rfl

lemma root_pair (g : Energy.Planar A k L) {t : Triple} (ht : t ∈ L.T) (q : Fourth S t)
    {G : Curve} (f : full G t) : Secants.hits S G (parent t) := by
  change 1 < _
  apply one_lt_card.mpr
  refine ⟨chart.symm t.1,mem_filter.mpr ⟨q.1,left_mem_affineSpan_pair ..,?_⟩,
    chart.symm t.2.1,mem_filter.mpr ⟨q.2.1,right_mem_affineSpan_pair ..,?_⟩,?_⟩
  · rw [back]
    exact f.1
  · rw [back]
    exact f.2.1
  intro h
  exact (g.valid t ht).1.ne (show (0 : Fin 3) ≠ 1 by decide) (chart.symm.injective h)

lemma per_parent (sub : B ⊆ L.T) (four : ∀ t ∈ B, Fourth S t) :
    B.card ≤ (B.image parent).card*16 := by
  apply group_bound parent (B.image parent) (fun _ h => mem_image_of_mem _ h)
  intro l hl U u same
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
  let T := S.filter fun p => p ∈ parent t
  have size : T.card = 4 := four_points (four t ht).2.2
  let f (x : Triple) := (chart.symm x.1,chart.symm x.2.1)
  have m : Set.MapsTo f (↑U) (↑(T ×ˢ T)) := by
    intro v hv
    obtain ⟨a,b,_⟩ := four v (u hv)
    refine mem_product.mpr ⟨mem_filter.mpr ⟨a,?_⟩,mem_filter.mpr ⟨b,?_⟩⟩
    · rw [← same v hv]
      exact left_mem_affineSpan_pair ..
    rw [← same v hv]
    exact right_mem_affineSpan_pair ..
  have i : Set.InjOn f (↑U) := by
    intro v hv w hw e
    obtain ⟨x,y⟩ := Prod.mk.inj e
    have a := chart.symm.injective x
    have b := chart.symm.injective y
    have h : (v.1,v.2.1,v.2.2) ∈ L.T := sub (u hv)
    rw [a,b] at h
    exact Prod.ext a (Prod.ext b (L.xy _ _ _ _ h (sub (u hw))))
  exact (card_le_card_of_injOn f m i).trans_eq (by rw [card_product,size])

theorem rare_four (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {A : Finset P} {k : ℕ} {L : Latin} {B : Finset Triple},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Energy.Planar A k L →
      B ⊆ L.T → (∀ t ∈ B, Fourth S t) → Rare B S.card K := by
  have kp' : 0 < (K : ℝ) := by exact_mod_cast kp
  obtain ⟨N,few⟩ := Secants.few_secants 3 ((K:ℝ)*16)⁻¹ (by positivity)
  refine ⟨N,?_⟩
  intro S A k L B big cap g sub four G ng d
  let T := B.filter (full G)
  have tb : T ⊆ B := filter_subset ..
  have rich : ∀ l ∈ T.image parent, l ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    exact (four _ (tb ht)).2.2
  have all : ∀ l ∈ T.image parent, Secants.hits S G l := by
    intro l hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    exact root_pair g (sub (tb ht)) (four _ (tb ht)) (mem_filter.mp ht).2
  have h := few S big cap G ng d _ rich all
  have lt : ((T.image parent).card:ℝ)*((K:ℝ)*16) < (S.card:ℝ)^2 := by
    rw [mul_comm]
    exact (lt_inv_mul_iff₀ (by positivity : 0 < (K:ℝ)*16)).mp h
  rw [mul_comm,mul_assoc,show (16:ℝ)*_ = _ from mul_comm _ _] at lt
  refine (Nat.mul_le_mul_left K (per_parent (tb.trans sub) (fun _ ht => four _ (tb ht)))).trans ?_
  exact_mod_cast lt.le
end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.rare_four
