import CompactColors

/-!
# Trimming a continuous connector between two thickened compact patches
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


lemma leave_return {f : ℝ → ℝ²} (c : Continuous f) (s : f 0 ∈ K) (t : f 1 ∈ J)
    (a : IsCompact K) (b : IsCompact J) (d : Disjoint K J) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ f u ∈ K ∧ f v ∈ J ∧
      ∀ w ∈ Set.Ioo u v, f w ∉ K ∧ f w ∉ J := by
  have h : IsCompact (Set.Icc (0:ℝ) 1 ∩ f ⁻¹' K) :=
    isCompact_Icc.inter_right (a.isClosed.preimage c)
  obtain ⟨u,⟨⟨i,l⟩,m⟩,best⟩ := h.exists_isGreatest ⟨0,⟨le_rfl,zero_le_one⟩,s⟩
  have g : IsCompact (Set.Icc u 1 ∩ f ⁻¹' J) :=
    isCompact_Icc.inter_right (b.isClosed.preimage c)
  obtain ⟨v,⟨⟨r,k⟩,n⟩,low⟩ := g.exists_isLeast ⟨1,⟨l,le_rfl⟩,t⟩
  have ne : u ≠ v := by
    rintro rfl
    exact Set.disjoint_left.mp d m n
  refine ⟨u,v,i,r.lt_of_ne ne,k,m,n,?_⟩
  intro w hw
  exact ⟨fun e => hw.1.not_ge (best ⟨⟨i.trans hw.1.le,hw.2.le.trans k⟩,e⟩),
    fun e => hw.2.not_ge (low ⟨⟨hw.1.le,hw.2.le.trans k⟩,e⟩)⟩

theorem cut_connector (s : a ∈ K) (t : b ∈ J) (ck : IsCompact K) (cj : IsCompact J)
    (d : Disjoint K J) (dp : 0 < δ) :
    ∃ C ⊆ segment ℝ a b, IsCompact C ∧ IsPreconnected C ∧
      Disjoint C K ∧ Disjoint C J ∧
      ¬Disjoint C (cthickening δ K) ∧ ¬Disjoint C (cthickening δ J) := by
  let f := fun t : ℝ => AffineMap.lineMap a b t
  have c : Continuous f := by unfold f; simp_rw [AffineMap.lineMap_apply_module]; fun_prop
  obtain ⟨u,v,lo,lt,hi,i,j,avoid⟩ :=
    leave_return c (by simpa [f] using s) (by simpa [f] using t) ck cj d
  obtain ⟨m,um,mv⟩ := exists_between lt
  have p : ∀ᶠ r in 𝓝[>] u, f r ∈ thickening δ K :=
    (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (isOpen_thickening.mem_nhds (thick_mem dp i))
  have q : ∀ᶠ r in 𝓝[<] v, f r ∈ thickening δ J :=
    (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (isOpen_thickening.mem_nhds (thick_mem dp j))
  obtain ⟨l,cl,ul,lm⟩ := (p.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT um))).exists
  obtain ⟨r,cr,mr,rv⟩ := (q.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT mv))).exists
  have le := lm.le.trans mr.le
  have inside (w : ℝ) (h : w ∈ Set.Icc l r) : w ∈ Set.Ioo u v :=
    ⟨ul.trans_le h.1,h.2.trans_lt rv⟩
  refine ⟨f '' Set.Icc l r,?_,isCompact_Icc.image c,isPreconnected_Icc.image _ c.continuousOn,
    ?_,?_,?_,?_⟩
  · rintro _ ⟨w,h,rfl⟩
    rw [segment_eq_image_lineMap]
    exact ⟨w,⟨lo.trans (inside w h).1.le,(inside w h).2.le.trans hi⟩,rfl⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨w,h,rfl⟩
    exact (avoid _ (inside w h)).1
  · apply Set.disjoint_left.mpr
    rintro _ ⟨w,h,rfl⟩
    exact (avoid _ (inside w h)).2
  · exact fun b => Set.disjoint_left.mp b ⟨l,⟨le_rfl,le⟩,rfl⟩ (thickening_subset_cthickening _ _ cl)
  exact fun b => Set.disjoint_left.mp b ⟨r,⟨le,le_rfl⟩,rfl⟩ (thickening_subset_cthickening _ _ cr)

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.cut_connector
