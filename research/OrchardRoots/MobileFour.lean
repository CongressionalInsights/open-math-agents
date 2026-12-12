import MobileCurves
import GroundFans

/-!
# Endpoint freedom with fixed middle marks is uniformly sparse on four-point lines
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)

variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}

lemma from_four (o : Trio S T y x z) :
    Records (S.image chart) T (chart ∘ x) (chart ∘ y) (chart ∘ z) := by
  refine ⟨fun _ h => mem_image_of_mem _ (o.first _ h).1,
    fun _ h => mem_image_of_mem _ (o.pivot _ h).1,
    fun _ h => mem_image_of_mem _ (o.last _ h).1,
    fun _ h => chart.injective.ne (o.xz _ h),fun _ h => chart.injective.ne (o.zy _ h),?_,?_⟩
  · intro l hl
    simp only [Function.comp_apply]
    apply line_chart
    rw [line_through (o.sub l hl) (o.pivot _ hl).2 (o.first _ hl).2 (o.xy _ hl).symm]
    exact (o.last _ hl).2
  intro a ha b hb e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  exact o.unique ha hb (chart.injective u) (chart.injective v)

lemma two_hits {F G : Curve} (o : Trio S T y x z) (sub : U ⊆ T)
    (van : ∀ i ∈ U, value F (chart (x i)) = 0 ∧ value G (chart (z i)) = 0) :
    ∀ i ∈ U, Secants.hits S (F*G) i := by
  intro l hl
  change 1 < _
  apply one_lt_card.mpr
  refine ⟨x l,mem_filter.mpr ⟨(o.first _ (sub hl)).1,(o.first _ (sub hl)).2,?_⟩,
    z l,mem_filter.mpr ⟨(o.last _ (sub hl)).1,(o.last _ (sub hl)).2,?_⟩,o.xz l (sub hl)⟩
  · rw [←coordinates (x l),map_mul]
    exact mul_eq_zero_of_left (van l hl).1 _
  rw [←coordinates (z l),map_mul]
  exact mul_eq_zero_of_right _ (van l hl).2

/-- The pivot mark can be chosen differently for each line. Whenever the
families of velocities with those pivots fixed are surjective at the chosen
first endpoints, there are o(n²) such original lines. -/
theorem few_mobile (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Trio S T y x z →
      (∀ i ∈ T, Mobile T (chart ∘ x) (chart ∘ y) (chart ∘ z) (chart (x i))) →
      C*T.card < S.card^2 := by
  obtain ⟨D,N,dp,get⟩ := mobile_curves 4 C (by decide) cp
  have rp : 0 < (D:ℝ) := by exact_mod_cast dp
  obtain ⟨M,few⟩ := Secants.few_secants 12 (D:ℝ)⁻¹ (by positivity)
  refine ⟨max N M,?_⟩
  intro S T x y z big cap o free
  obtain ⟨sn,sm⟩ := max_le_iff.mp big
  by_contra! mass
  obtain ⟨U,us,q,F,G,nf,ng,fd,gd,van⟩ := get sn card_image_le
    (capped_of_green (cap_chart cap Subset.rfl)) (from_four o) free mass
  have deg : (F*G).totalDegree ≤ 12 := (totalDegree_mul ..).trans (Nat.add_le_add fd gd)
  have lt := (lt_inv_mul_iff₀ rp).mp (few S sm cap _ (mul_ne_zero nf ng) deg U
    (fun _ h => o.sub _ (us h)) (two_hits o us van))
  exact lt.not_ge (by exact_mod_cast q)

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.few_mobile
