import Mathlib

namespace FullLineMotions

/-- If both the scalar weight and its product with the line coordinate
interpolate affinely on a triple at 0,1,t, the endpoint weights agree. -/
theorem constant_multiplier {t a b h : ℝ} (ht : t ≠ 0) (ht' : t ≠ 1)
    (weight : h = (1-t)*a + t*b) (product_weight : t*h = t*b) : a = b := by
  have hp : t * ((1-t)*(a-b)) = 0 := by
    rw [weight] at product_weight
    linarith only [show t * ((1-t)*(a-b)) = t * ((1-t)*a+t*b) - t*b by ring,
      product_weight]
  have h1 : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht')
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ht)).resolve_left h1)

/-- On a line y=m*x+b the two nonsymmetric cusp velocity fields have
affine normal velocities. These are identities at the actual root t. -/
theorem cusp_normal_fields {t m b : ℝ} (ht : t^3 = m*t+b) :
    t^7-m*(2*t^5) = (b^2-m^3)*t-m^2*b ∧
    2*t^9-m*(3*t^7) = (3*m*b^2-m^4)*t + 2*b^3-m^3*b := by
  constructor
  · linear_combination (t^4-m*t^2+b*t-m^2)*ht
  · linear_combination (2*t^6-m*t^4+2*b*t^3-m^2*t^2+m*b*t-m^3+2*b^2)*ht

/-- Restrict old exact motions to the surviving marks. An unpatchable
velocity which becomes exact there strictly increases the kernel dimension. -/
theorem kernel_gain_after_erasure {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (old : Submodule ℝ V) (newKernel : Submodule ℝ W) [FiniteDimensional ℝ newKernel]
    (restrict : V →ₗ[ℝ] W) (inj : Function.Injective (restrict.comp old.subtype))
    (survives : ∀ w : old, restrict (w : V) ∈ newKernel)
    (v : V) (exactAfter : restrict v ∈ newKernel)
    (cannotPatch : ∀ w : old, restrict (w : V) ≠ restrict v) :
    Module.finrank ℝ old < Module.finrank ℝ newKernel := by
  let f := restrict.comp old.subtype
  have hle : LinearMap.range f ≤ newKernel := by
    rintro _ ⟨w, rfl⟩
    exact survives w
  have hlt : LinearMap.range f < newKernel := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hv : restrict v ∈ LinearMap.range f := heq.symm ▸ exactAfter
    obtain ⟨w, hw⟩ := hv
    exact cannotPatch w hw
  rw [← LinearMap.finrank_range_of_inj (f := f) inj]
  exact Submodule.finrank_lt_finrank_of_lt hlt

end FullLineMotions
