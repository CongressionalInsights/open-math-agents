import DualCuts
import SzTrotter

/-!
# From the checked Erdős 1069 solution to a dual-plane incidence estimate

This file uses the project's actual solution, renamed at import time, for
the bound on rich lines. It only invokes the proved API of the problem file.
-/
namespace OrchardRoots.Spatial
open Finset Erdos1069 EuclideanGeometry
open scoped Classical
noncomputable section

def coord : ℝ² ≃ₗ[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)

lemma cut_is_line (Q : Finset Plane) (a b c : ℝ) (ab : a ≠ 0 ∨ b ≠ 0)
    (sz : 2 ≤ (cut Q a b c).card) :
    ∃ L : AffineSubspace ℝ ℝ², IsLine L ∧
      cut Q a b c = Q.filter (fun x => coord.symm x ∈ L) := by
  obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp sz
  let L := line[ℝ,coord.symm z,coord.symm w]
  refine ⟨L,Erdos211.isLine_pair (coord.symm.injective.ne ne),?_⟩
  have ez := (mem_filter.mp hz).2
  have ew := (mem_filter.mp hw).2
  change a*z.1+b*z.2=c at ez
  change a*w.1+b*w.2=c at ew
  ext x
  unfold cut
  rw [mem_filter,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro e
    obtain ⟨t,eq⟩ := line_parameter ab ne ez ew e
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨t,?_⟩
    simp only [eq,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub]
    abel
  · intro h
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    have eq := congrArg coord ht
    simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub,
      LinearEquiv.apply_symm_apply] at eq
    rw [← eq]
    change a * (t*(w.1-z.1)+z.1) + b*(t*(w.2-z.2)+z.2) = c
    linear_combination t*ew + (1-t)*ez

lemma upper_lines (B : ℕ) (hb : 0 < B) : ∃ M : ℕ, 0 < M ∧
    ∀ n ≥ 2*B, ∀ s : Finset ℝ², s.card = n^2 →
      (richLines s (n/B)).ncard ≤ M*n := by
  obtain ⟨C,hc,h⟩ := OMA.SzTrotterSolution
  obtain ⟨K,hK⟩ := exists_nat_gt C
  have kpos : 0 < K := by exact_mod_cast hc.trans hK
  refine ⟨K*(2*B)^3,by positivity,?_⟩
  intro n hn s card
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  have hk : 0 < n/B := by omega
  have le : n ≤ 2*B*(n/B) := by
    have lt := (Nat.div_lt_iff_lt_mul hb).mp (show n/B < n/B+1 by omega)
    nlinarith [Nat.mul_le_mul_left B two]
  have hkn : ((n/B:ℕ):ℝ) ≤ Real.sqrt ((n^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
    exact_mod_cast Nat.div_le_self n B
  have bound := (le_div_iff₀ (by positivity : 0 < ((n/B:ℕ):ℝ)^3)).mp
    (h _ _ _ card two hkn)
  have aux : (richLines s (n/B)).ncard*(n/B)^3 ≤ K*(n^2)^2 := by
    exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right hK.le (by positivity))
  apply Nat.le_of_mul_le_mul_right (c := (n/B)^3) _ (by positivity)
  calc
    _ ≤ _ := aux
    _ = (K*n)*n^3 := by ring
    _ ≤ (K*n)*(2*B*(n/B))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by ring

theorem dual_bound : SecantBound := by
  intro B hb
  obtain ⟨M,hm,bound⟩ := upper_lines B hb
  refine ⟨M,hm,?_⟩
  intro n hn Q qn
  have two : 2 ≤ n/B := (Nat.le_div_iff_mul_le hb).mpr hn
  obtain ⟨s,sub,sz⟩ := Infinite.exists_superset_card_eq (Q.image coord.symm)
    (n^2) (card_image_le.trans qn)
  let F := richLines_finite s two
  let trace := fun L : AffineSubspace ℝ ℝ² => Q.filter fun x => coord.symm x ∈ L
  refine ⟨F.toFinset.image trace,card_image_le.trans ?_,?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ F]
    exact bound n hn _ sz
  intro a b c ab big
  have lo : n/B ≤ (cut Q a b c).card := by
    apply Nat.div_le_of_le_mul
    exact big
  obtain ⟨L,isline,eq⟩ := cut_is_line Q a b c ab (two.trans lo)
  refine mem_image.mpr ⟨L,Set.Finite.mem_toFinset _ |>.mpr ?_,eq.symm⟩
  refine ⟨isline,lo.trans ?_⟩
  have inc : (↑((cut Q a b c).image coord.symm) : Set ℝ²) ⊆
      (s : Set ℝ²) ∩ (L : Set ℝ²) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [eq] at hy
    obtain ⟨ym,yl⟩ := mem_filter.mp hy
    exact ⟨sub (mem_image_of_mem _ ym),yl⟩
  have u := Set.ncard_le_ncard inc (s.finite_toSet.inter_of_left _)
  simpa only [Set.ncard_coe_finset,card_image_of_injective _ coord.symm.injective] using u

end
end OrchardRoots.Spatial

#print axioms OrchardRoots.Spatial.dual_bound
