import CloseCoefficients

/-!
# Transporting the rational function field along independent tuples
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open MvPolynomial
variable {A J I : Type} {u : Ultrafilter A}
variable {K E L : Type} [Field K] [Field E] [Field L]
variable {ι : Type} [Algebra K E] [Algebra K L] {b : ι → E} {z : ι → L}

abbrev spanField (K : Type) [Field K] [Algebra K E] (b : ι → E) :=
  IntermediateField.adjoin K (Set.range b)

def gen (K : Type) [Field K] [Algebra K E] (b : ι → E) (j : ι) : spanField K b :=
  ⟨b j,IntermediateField.subset_adjoin K _ (Set.mem_range_self _)⟩

def change (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z) :
    spanField K b ≃ₐ[K] spanField K z := h.aevalEquivField.symm.trans s.aevalEquivField

lemma at_generator (h : AlgebraicIndependent K b) (j : ι) :
    h.aevalEquivField (algebraMap (MvPolynomial ι K) _ (X j)) = gen K b j := by
  apply Subtype.ext
  rw [h.aevalEquivField_algebraMap_apply_coe,aeval_X]
  rfl

lemma change_gen (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z) (j : ι) :
    change h s (gen K b j) = gen K z j := by
  rw [←at_generator h,←at_generator s,change,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]

def morph (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z) :
    spanField K b →ₐ[K] L :=
  (spanField K z).val.comp (change h s).toAlgHom

lemma morph_gen (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z) (j : ι) :
    morph h s (gen K b j) = z j := by
  change (change h s (gen K b j)).val = _
  rw [change_gen]
  rfl

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.morph_gen
