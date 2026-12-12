import RationalMap
import FreshBasis

/-!
# The rational embedding of the perturbed basis is near the identity
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

variable {A J K E : Type} [Field K] [Field E] {u : Ultrafilter A}
  [Algebra K E] [Algebra K (Ultra u E)] {b : J → E} {z : J → Ultra u E}
  [TopologicalSpace E] [IsTopologicalDivisionRing E]

set_option maxHeartbeats 800000 in
theorem morph_near (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z)
    (comm : ∀ k, algebraMap K (Ultra u E) k = constMap u E (algebraMap K E k))
    (close : ∀ j, Near (z j) (b j)) (x : spanField K b) :
    Near (morph h s x) (algebraMap (spanField K b) E x) := by
  let f := morph h s
  have claim (r : E) (hr : r ∈ spanField K b) : Near (f ⟨r,hr⟩) r := by
    induction hr using IntermediateField.adjoin_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      change Near (morph h s (gen K b j)) (b j)
      rw [morph_gen]
      exact close _
    | algebraMap k =>
      change Near (f (algebraMap K (spanField K b) k)) (algebraMap K E k)
      rw [f.commutes,comm]
      exact same _
    | add a d ha hd pa pd =>
      have ht := pa.add pd
      rw [←map_add] at ht
      exact ht
    | mul a d ha hd pa pd =>
      have ht := pa.mul pd
      rw [←map_mul] at ht
      exact ht
    | inv a ha pa =>
      by_cases zero : a = 0
      · subst a
        change Near (f (0:spanField K b)⁻¹) _
        rw [inv_zero,inv_zero,map_zero]
        exact same 0
      have ht := pa.inv zero
      rw [←map_inv₀] at ht
      exact ht
  exact claim x.val x.property

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.morph_near
