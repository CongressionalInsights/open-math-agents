import FormalConjecturesForMathlib.Geometry.«2d»
import ObliqueCapture

namespace Erdos101ObliqueCapture
open EuclideanGeometry
open scoped Classical

/-- Specialize the counting theorem to the pinned project's real Euclidean
plane, its noncollinearity cap, and its actual four-point line predicate. -/
noncomputable def plane : Geometry ℝ where
  Point := ℝ²
  Line := AffineSubspace ℝ ℝ²
  join z := line[ℝ,z.1,z.2]
  coord p i := p i
  on p L := p ∈ L
  four W L := L ∈ linesWithPointsFor 4 (W : Set ℝ²)
  cap W := NonCollinearFor 5 (W : Set ℝ²)
  cap_mono h hnc := NonCollinearFor.subset (Finset.coe_subset.mpr h) hnc
  through_unique hL hp hu hne := by
    obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hu hne

theorem plane_oblique_sparse :
    FixedShapeSparse plane → LocalLists plane → ObliqueSparse plane :=
  obliqueSparse_of_localLists plane
end Erdos101ObliqueCapture
