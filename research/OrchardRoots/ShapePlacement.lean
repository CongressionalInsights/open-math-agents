import ShapeLines
import SixChoices

/-!
# The new labels preserve the original line cap and the four marks
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Motion Balance Freeze OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y : Finset ℝ²} {T U : Finset Sweep.Line} {l : Sweep.Line}
  {q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {z : Coord B ℝ}
  {m C M r : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ}

lemma Faithful.cap (h : Faithful B g) (cap : NonCollinearFor 5 (B : Set ℝ²)) :
    NonCollinearFor 5 ((B.image g : Finset ℝ²) : Set ℝ²) := by
  intro A sub _ size col
  let W := B.filter fun x => g x ∈ A
  have exactA : (↑(W.image g) : Set ℝ²) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hp).2
    intro hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
  have wb : W ⊆ B := filter_subset ..
  rw [←exactA,Set.ncard_coe_finset,card_image_of_injOn (h.inj.mono (coe_subset.mpr wb))] at size
  apply cap W (coe_subset.mpr wb) W.finite_toSet (by rwa [Set.ncard_coe_finset])
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < W.card by omega)
  have diff : g a ≠ g b := fun e => ne (h.inj (wb ha) (wb hb) e)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,b -ᵥ a,fun p hp => ?_⟩
  have gp : g p ∈ line[ℝ,g a,g b] := col.mem_affineSpan_of_mem_of_ne
    (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hp).2 diff
  have on := (h.line_iff a (wb ha) b (wb hb) ne p (wb hp)).mp gp
  rw [←vsub_vadd p a,vadd_left_mem_affineSpan_pair] at on
  obtain ⟨t,eq⟩ := on
  exact ⟨t,by rw [eq,vsub_vadd]⟩

lemma Faithful.four (h : Faithful B g) (hl : l ∈ four B) :
    ∃ L ∈ four (B.image g), ∀ p ∈ B, p ∈ l → g p ∈ L := by
  obtain ⟨a,ha,b,hb,ne,rfl⟩ := hl.1
  let M := line[ℝ,g a,g b]
  have diff : g a ≠ g b := fun e => ne (h.inj ha hb e)
  have eq : (↑M : Set ℝ²) ∩ ↑(B.image g) =
      ↑((B.filter (fun p => p ∈ line[ℝ,a,b])).image g) := by
    ext x
    constructor
    · rintro ⟨on,m⟩
      obtain ⟨p,hp,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(h.line_iff _ ha _ hb ne _ hp).mp on⟩,rfl⟩
    intro e
    obtain ⟨p,m,rfl⟩ := mem_image.mp e
    obtain ⟨hp,on⟩ := mem_filter.mp m
    exact ⟨(h.line_iff _ ha _ hb ne _ hp).mpr on,mem_image_of_mem _ hp⟩
  refine ⟨M,⟨⟨g a,mem_image_of_mem _ ha,g b,mem_image_of_mem _ hb,diff,rfl⟩,?_⟩,
    fun p hp => (h.line_iff _ ha _ hb ne p hp).mpr⟩
  rw [eq,Set.ncard_coe_finset,card_image_of_injOn (h.inj.mono (coe_subset.mpr (filter_subset ..)))]
  exact four_points hl

theorem placement_of_shape (h : Faithful B g) (cap : NonCollinearFor 5 (B : Set ℝ²))
    (sub : ∀ l ∈ T, l ∈ four B) (fix : ∀ l ∈ T, g (q l) = q l) :
    ∃ L, Track.Placement B T q g L := by
  choose! L m z using fun l hl => h.four (sub l hl)
  exact ⟨L,h.inj,h.cap cap,fix,m,z⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.placement_of_shape
