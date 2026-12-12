import ColorSegments

/-!
# Joining compact sets inside one region and separating nearby patches
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}

open scoped EuclideanGeometry
open Metric
variable {c : ℝ² → α} {a b w : ℝ²} {J : Set ℝ²}

open scoped Pointwise Topology
open Filter
variable {δ : ℝ} {K L₀ L₁ : Set ℝ²}


lemma compact_segment (a b : ℝ²) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  apply IsCompact.image isCompact_Icc
  change Continuous fun t : ℝ => AffineMap.lineMap a b t
  simp_rw [AffineMap.lineMap_apply_module]
  fun_prop

theorem connected_patch (h : ConvexColors c) (ne : K.Nonempty)
    (co : IsCompact K) (inside : ∀ u ∈ K, c u = x) :
    ∃ R : Set ℝ², K ⊆ R ∧ IsCompact R ∧ IsPreconnected R ∧ ∀ u ∈ R, c u = x := by
  obtain ⟨a,ha⟩ := ne
  let f := fun t : ℝ² × ℝ => AffineMap.lineMap a t.1 t.2
  have cnt : Continuous f := by
    unfold f
    simp_rw [AffineMap.lineMap_apply_module]
    fun_prop
  let R := ⋃ z : K, segment ℝ a z.val
  have eq : R = f '' (K ×ˢ Set.Icc 0 1) := by
    ext b
    constructor
    · intro p
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp p
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t,i,j⟩ := hz
      exact ⟨(z,t),⟨z.property,i⟩,j⟩
    rintro ⟨⟨v,t⟩,⟨i,j⟩,rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨v,i⟩,?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨t,j,rfl⟩
  refine ⟨R,fun u e => Set.mem_iUnion.mpr ⟨⟨u,e⟩,right_mem_segment ..⟩,
    eq.symm ▸ (co.prod isCompact_Icc).image cnt,?_,?_⟩
  · exact isPreconnected_iUnion ⟨a,Set.mem_iInter.mpr fun _ => left_mem_segment ..⟩
      (fun _ => (convex_segment ..).isPreconnected)
  intro b i
  obtain ⟨z,j⟩ := Set.mem_iUnion.mp i
  exact (h x).segment_subset (inside _ ha) (inside _ z.property) j

lemma connected_thick (co : IsCompact K) (p : IsPreconnected K) (d : 0 < δ) :
    IsPreconnected (cthickening δ K) := by
  have eq : K + closedBall 0 δ = cthickening δ K := by
    rw [co.add_closedBall d.le,zero_vadd]
  rw [←eq,←Set.add_image_prod]
  exact (p.prod isPreconnected_closedBall).image _ (by fun_prop)

lemma thick_mem (d : 0 < δ) (e : a ∈ K) : a ∈ thickening δ K :=
  mem_thickening_iff.mpr ⟨a,e,by rwa [dist_self]⟩

lemma thick_sub (δ : ℝ) (K : Set ℝ²) : K ⊆ cthickening δ K :=
  subset_closure.trans (closure_subset_cthickening ..)

lemma spare (co : IsCompact K) (ck : IsCompact J) (d : Disjoint K J) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Disjoint (cthickening δ K) (cthickening δ J) := by
  obtain ⟨t,l,b⟩ := d.exists_cthickenings co ck.isClosed
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT l)).mono fun _ i =>
    b.mono (cthickening_mono i.2.le _) (cthickening_mono i.2.le _)

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.connected_patch
#print axioms OrchardRoots.Reach.connected_thick
#print axioms OrchardRoots.Reach.spare
