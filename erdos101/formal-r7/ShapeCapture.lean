import FormalConjecturesForMathlib.Geometry.«2d»
import ListCapture

namespace Erdos101ListCapture
open EuclideanGeometry
open scoped Classical BigOperators

/-- The geometric application of large_class. The four marks are ordered only
on the individual carrier. Both listed witnesses must be distinct marks. -/
theorem four_point_shape_capture (W : Finset ℝ²)
    (R : Finset ℝ) (P : ℝ → Finset ℝ²) (F : ℝ → Finset (AffineSubspace ℝ ℝ²))
    (K n : ℕ) (hn : 0 < n)
    (hbudget : (∑ r ∈ R, (P r).card) ≤ K*n)
    (hmass : n^2 ≤ K*∑ r ∈ R, (F r).card)
    (hd : ∀ r ∈ R, P r ⊆ W ∧ ∀ L ∈ F r,
      L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (∃ p ∈ P r, ∃ u ∈ P r, p ≠ u ∧ p ∈ L ∧ u ∈ L) ∧
      ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
        Function.Injective (fun i => q i 0) ∧
        (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0))) :
    ∃ r ∈ R, n^2 < (K*K+1)^2*(F r).card ∧
      ∀ L ∈ F r, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
          Function.Injective (fun i => q i 0) ∧
          (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0)) := by
  classical
  have hpair (r : ℝ) (hr : r ∈ R) (L : AffineSubspace ℝ ℝ²) (h : L ∈ F r) :
      ∃ p ∈ P r, ∃ u ∈ P r, line[ℝ,p,u] = L := by
    obtain ⟨hL,⟨p,hp,u,hu,hne,hpL,huL⟩,_⟩ := (hd r hr).2 L h
    refine ⟨p,hp,u,hu,?_⟩
    obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL huL hne
  obtain ⟨r,hr,he⟩ := large_class (fun z : ℝ² × ℝ² => line[ℝ,z.1,z.2])
    R P F K n hn hbudget hmass hpair
  exact ⟨r,hr,he, fun L h => ⟨((hd r hr).2 L h).1,((hd r hr).2 L h).2.2⟩⟩
end Erdos101ListCapture
