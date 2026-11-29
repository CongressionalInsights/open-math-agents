import Mathlib

/-! In the affine normalization 0,1,u,v for the ordered cross-ratio used in
the Erdős 101 R7 notes, one projective parameter leaves one affine parameter free. -/
namespace GreenIteration.Ratio

theorem normalized {u v r : ℝ} (hv : v ≠ 0) (hu : u ≠ 1) :
    (v-u)/(v*(1-u)) = r ↔ v*(1-r+r*u) = u := by
  rw [div_eq_iff (mul_ne_zero hv (sub_ne_zero.mpr hu.symm))]
  constructor <;> intro h <;> linarith only [h]

theorem half_family {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    let v := 2*u/(1+u)
    u < v ∧ v < 1 ∧ (v-u)/(v*(1-u)) = 1/2 := by
  dsimp
  have hd : 0 < 1+u := by linarith
  have hv : 0 < 2*u/(1+u) := by positivity
  refine ⟨(lt_div_iff₀ hd).2 ?_,(div_lt_iff₀ hd).2 ?_,
    (normalized hv.ne' (ne_of_lt hu')).2 ?_⟩
  · nlinarith [mul_pos hu (sub_pos.mpr hu')]
  · linarith
  · field_simp
    ring

end GreenIteration.Ratio
