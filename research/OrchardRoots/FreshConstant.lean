import RationalMap

/-!
# An old transcendental constant stays transcendental over the fresh field
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

variable {J K E L : Type} [Field K] [Field E] [Field L] [Algebra K E]
  [Algebra K L] [Algebra E L] [IsScalarTower K E L]

theorem old_transcendental {e : E} (he : Transcendental K e)
    {z : J → L} (s : AlgebraicIndependent E z) :
    Transcendental (spanField K z) (algebraMap E L e) := by
  let c := fun _ : Unit => e
  have a : AlgebraicIndependent K c := algebraicIndependent_unique_type_iff.mpr he
  let f := algebraMap E L ∘ c
  have h : AlgebraicIndependent K (Sum.elim f z) := by
    apply (algebraicIndependent_equiv' (Equiv.sumComm Unit J)
      (f := Sum.elim z f) (by funext j; cases j <;> rfl)).mpr
    exact a.sumElim_comp s
  exact IntermediateField.transcendental_adjoin_iff.mpr
    (algebraicIndependent_unique_type_iff.mp (AlgebraicIndependent.sumElim_iff.mp h).2)

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.old_transcendental
