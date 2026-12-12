import FreshConstant

/-!
# An extension of the rational embedding moves all transcendental labels at once
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

variable {J K E L H : Type} [Field K] [Field E] [Field L] [Field H]
  [Algebra K E] [Algebra K L] {b : J → E} {z : J → L}
  [Algebra (spanField K b) H]

lemma send_base (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z)
    {g : H →+* L} (compat : ∀ r, g (algebraMap (spanField K b) H r) = morph h s r)
    (k : K) : g (algebraMap (spanField K b) H (algebraMap K _ k)) = algebraMap K L k := by
  rw [compat,(morph h s).commutes]

lemma keeps_trans (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z)
    {g : H →+* L} (compat : ∀ r, g (algebraMap (spanField K b) H r) = morph h s r)
    (i : H →ₐ[spanField K b] E) {d : H} (t : Transcendental K (i d)) :
    Transcendental K (g d) := by
  let : Algebra K H :=
    ((algebraMap (spanField K b) H).comp (algebraMap K (spanField K b))).toAlgebra
  let f : H →ₐ[K] L := { g with commutes' := send_base h s compat }
  let j : H →ₐ[K] E := { i.toRingHom with
    commutes' := by
      intro k
      change i (algebraMap (spanField K b) H (algebraMap K _ k)) = _
      rw [i.commutes,←IsScalarTower.algebraMap_apply] }
  exact fun alg => t (IsAlgebraic.algHom j ((isAlgebraic_algHom_iff f f.injective).mp alg))

lemma no_return [Algebra E L] [IsScalarTower K E L]
    (h : AlgebraicIndependent K b) (s : AlgebraicIndependent K z)
    (fresh : AlgebraicIndependent E z)
    {g : H →+* L} (compat : ∀ r, g (algebraMap (spanField K b) H r) = morph h s r)
    (i : H →ₐ[spanField K b] E) {d : H} (t : Transcendental K (i d))
    (alg : IsAlgebraic (spanField K b) d) (e : E) :
    g d ≠ algebraMap E L e := by
  intro eq
  have tr : Transcendental K e := by
    intro a
    apply keeps_trans h s compat i t
    rw [eq]
    exact (isAlgebraic_algebraMap_iff (algebraMap E L).injective).mpr a
  have a : IsAlgebraic (spanField K z) (g d) := by
    apply alg.ringHom_of_comp_eq (change h s) g (change h s).injective
    ext v
    exact (compat v).symm
  rw [eq] at a
  exact old_transcendental tr fresh a

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.no_return
