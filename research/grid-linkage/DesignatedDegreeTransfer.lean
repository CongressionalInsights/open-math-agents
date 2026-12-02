import Mathlib

/-! Dimension cost for applying supported relations to a larger evaluation space. -/

namespace DesignatedDegreeTransfer

/-- P is the space of higher-degree evaluations on the designated subset.
R applies a spanning family of supported carrier relations. -/
theorem evaluation_bound {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]
    (P : Submodule ℝ V) (R : V →ₗ[ℝ] W) :
    Module.finrank ℝ P ≤ Module.finrank ℝ (LinearMap.ker R) +
      Module.finrank ℝ (P.map R) := by
  let g := R.comp P.subtype
  let j : LinearMap.ker g →ₗ[ℝ] LinearMap.ker R :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : LinearMap.ker R => (x : V)) h
  have bound := LinearMap.finrank_le_finrank_of_injective hinj
  have eq := g.finrank_range_add_finrank_ker
  have hg : LinearMap.range g = P.map R := by
    rw [show g = R.comp P.subtype from rfl, LinearMap.range_comp, P.range_subtype]
  rw [hg] at eq
  omega

end DesignatedDegreeTransfer
