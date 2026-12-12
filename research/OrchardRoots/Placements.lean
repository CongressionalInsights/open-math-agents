import RealLayers

/-!
# Seven placements of the original labels with the pivots unchanged
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}

structure Placement (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²)
    (g : ℝ² → ℝ²) (L : Sweep.Line → Sweep.Line) : Prop where
  inj : Set.InjOn g (↑S)
  cap : NonCollinearFor 5 ((S.image g : Finset ℝ²) : Set ℝ²)
  fix : ∀ l ∈ T, g (q l) = q l
  rich : ∀ l ∈ T, L l ∈ four (S.image g)
  map : ∀ l ∈ T, ∀ p ∈ S, p ∈ l → g p ∈ L l

structure Copies (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²)
    (f : Fin 7 → ℝ² → ℝ²) (w : Fin 7 → Sweep.Line → Sweep.Line) : Prop where
  sub : ∀ l ∈ T, l ∈ four S
  pivot : ∀ l ∈ T, q l ∈ S ∧ q l ∈ l
  place : ∀ i, Placement S T q (f i) (w i)
  sep : ∀ l ∈ T, Function.Injective (fun i => w i l)

lemma Placement.restrict (h : Placement S T q g L) (sub : U ⊆ T) : Placement S U q g L :=
  ⟨h.inj,h.cap,fun _ t => h.fix _ (sub t),fun _ t => h.rich _ (sub t),
    fun _ t => h.map _ (sub t)⟩

lemma Placement.exact (h : Placement S T q g L) (sub : ∀ l ∈ T, l ∈ four S) (hl : l ∈ T) :
    (S.filter fun p => p ∈ l).image g = (S.image g).filter fun p => p ∈ L l := by
  apply eq_of_subset_of_card_le
  · intro _ e
    obtain ⟨p,m,rfl⟩ := mem_image.mp e
    obtain ⟨ps,pl⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem _ ps,h.map _ hl p ps pl⟩
  rw [four_points (h.rich l hl),card_image_of_injOn
    (h.inj.mono (coe_subset.mpr (filter_subset ..))),four_points (sub _ hl)]

lemma Placement.reflect (h : Placement S T q g L) (sub : ∀ l ∈ T, l ∈ four S) (hl : l ∈ T)
    {p : ℝ²} (hp : p ∈ S) (e : g p ∈ L l) : p ∈ l := by
  have m : g p ∈ (S.image g).filter (fun a => a ∈ L l) := mem_filter.mpr ⟨mem_image_of_mem _ hp,e⟩
  rw [←h.exact sub hl] at m
  obtain ⟨b,hb,eq⟩ := mem_image.mp m
  obtain ⟨bs,bl⟩ := mem_filter.mp hb
  rwa [←h.inj bs hp eq]

lemma Placement.distinct (h : Placement S T q g L) (sub : ∀ l ∈ T, l ∈ four S) :
    Set.InjOn L (↑T) := by
  intro a ha b hb e
  obtain ⟨p,pm,r,rm,ne⟩ := one_lt_card.mp
    (show 1 < (S.filter fun p => p ∈ a).card by rw [four_points (sub _ ha)];decide)
  obtain ⟨ps,pa⟩ := mem_filter.mp pm
  obtain ⟨rs,ra⟩ := mem_filter.mp rm
  have pb := h.reflect sub hb ps (e ▸ h.map a ha p ps pa)
  have rb := h.reflect sub hb rs (e ▸ h.map a ha r rs ra)
  exact (line_through (sub _ ha) pa ra ne).symm.trans (line_through (sub _ hb) pb rb ne)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.Placement.distinct
