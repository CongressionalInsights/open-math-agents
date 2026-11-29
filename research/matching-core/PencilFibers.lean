import Mathlib

/-! Count distinct original pairs after assigning projective parameter labels
to the regular endpoints of a pencil. Base-point pairs can be discarded first. -/
namespace MatchingCore
open Finset
open scoped Classical

private theorem parts {Z K : Type*} [DecidableEq K] (L : Finset K)
    (D : Finset Z) (f : Z → K) (hf : ∀ z ∈ D, f z ∈ L) :
    (∑ i ∈ L, ((D.filter fun z => f z = i).card : ℝ)) = D.card := by
  exact_mod_cast (card_eq_sum_card_fiberwise hf).symm

/-- With disjoint roles in an n-point set, a shared parameter accounts for
at least (2e/n)^2 of the e regular matching pairs. -/
theorem heavy_fiber {X Y K : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq K]
    (A : Finset X) (B : Finset Y) (E : Finset (X × Y)) (s : X → K) (t : Y → K)
    (ends : E ⊆ A ×ˢ B) (matchLabel : ∀ p ∈ E, s p.1 = t p.2) (ne : E.Nonempty) :
    ∃ k ∈ A.image s, (2*(E.card : ℝ))^2 ≤ ((A.card : ℝ)+B.card)^2 *
      ((E.filter fun p => s p.1 = k).card : ℝ) := by
  classical
  let L := A.image s ∪ B.image t
  let row (k : K) := A.filter fun a => s a = k
  let col (k : K) := B.filter fun b => t b = k
  let part (k : K) := E.filter fun p => s p.1 = k
  obtain ⟨p,hp⟩ := ne
  have has : L.Nonempty := ⟨s p.1,mem_union_left _ (mem_image_of_mem _ (mem_product.mp (ends hp)).1)⟩
  obtain ⟨k,hk,largest⟩ := exists_max_image L (fun i => (part i).card) has
  have counts : (∑ i ∈ L, ((part i).card : ℝ)) = E.card := by
    apply parts L E (fun z : X × Y => s z.1)
    intro z hz
    exact mem_union_left _ (mem_image_of_mem s (a := z.1) (mem_product.mp (ends hz)).1)
  have ra : (∑ i ∈ L, ((row i).card : ℝ)) = A.card :=
    parts L A s (fun z hz => mem_union_left _ (mem_image_of_mem s hz))
  have cb : (∑ i ∈ L, ((col i).card : ℝ)) = B.card :=
    parts L B t (fun z hz => mem_union_right _ (mem_image_of_mem t hz))
  have positive : (part k).Nonempty := by
    apply card_pos.mp
    exact (card_pos.mpr (show (part (s p.1)).Nonempty from ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)).trans_le
      (largest _ (mem_union_left _ (mem_image_of_mem _ (mem_product.mp (ends hp)).1)))
  obtain ⟨q,hq⟩ := positive
  obtain ⟨hq,eq⟩ := mem_filter.mp hq
  refine ⟨k,eq ▸ mem_image_of_mem _ (mem_product.mp (ends hq)).1,?_⟩
  let u := Real.sqrt ((part k).card : ℝ)
  have hs (i : K) (hi : i ∈ L) :
      2*((part i).card : ℝ) ≤ u*(((row i).card : ℝ)+(col i).card) := by
    have inside : part i ⊆ row i ×ˢ col i := by
      intro e he
      obtain ⟨hE,hc⟩ := mem_filter.mp he
      obtain ⟨a,b⟩ := mem_product.mp (ends hE)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,hc⟩,mem_filter.mpr ⟨b,(matchLabel e hE).symm.trans hc⟩⟩
    have area : ((part i).card : ℝ) ≤ (row i).card * ((col i).card : ℝ) := by
      exact_mod_cast (card_product .. ▸ card_le_card inside : (part i).card ≤ (row i).card*(col i).card)
    let v := Real.sqrt ((part i).card : ℝ)
    have vv : v^2 = (part i).card := Real.sq_sqrt (by positivity)
    have uv : v ≤ u := Real.sqrt_le_sqrt (by exact_mod_cast largest i hi)
    have am : 2*v ≤ (row i).card + ((col i).card : ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_nonneg (((row i).card : ℝ)-(col i).card)]
    calc
      _ = v*(2*v) := by nlinarith only [vv]
      _ ≤ u*(((row i).card : ℝ)+(col i).card) := mul_le_mul uv am (by dsimp [v]; positivity) (Real.sqrt_nonneg _)
  have sum := sum_le_sum hs
  rw [← mul_sum,← mul_sum,sum_add_distrib] at sum
  change (∑ i ∈ L, ((part i).card : ℝ)) = E.card at counts
  rw [counts] at sum
  change (∑ i ∈ L, ((row i).card : ℝ)) = A.card at ra
  change (∑ i ∈ L, ((col i).card : ℝ)) = B.card at cb
  rw [ra,cb] at sum
  have h := pow_le_pow_left₀ (by positivity) sum 2
  have usq : u^2 = (part k).card := Real.sq_sqrt (by positivity)
  rwa [mul_pow u,usq,mul_comm ((part k).card : ℝ)] at h

end MatchingCore
#print axioms MatchingCore.heavy_fiber
