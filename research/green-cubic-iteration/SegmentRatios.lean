import Ratio

/-! A bounded set of projective cross-ratios and bounded ratios of two
disjoint directed segments force bounded three-mark affine ratios in one chart. -/
namespace GreenIteration.Ratio
open Finset
open scoped Classical

/-- For marks at 0,1,u,u+d, the two possible values of u at fixed nonzero
cross-ratio r and signed gap d are exchanged by u ↦ 1-d-u. -/
theorem gap_fiber {r d u x : ℝ} (hr : r ≠ 0)
    (hu : r*((u+d)*(1-u)) = d) (hx : r*((x+d)*(1-x)) = d) :
    u = x ∨ u = 1-d-x := by
  have h : r*((u-x)*(1-d-u-x)) = 0 := by linarith only [hu,hx]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr) with eq | eq
  · left; linarith
  · right; linarith

/-- The finite output is uniform over all fibers and charts. -/
theorem joint_parameters (K D : Finset ℝ) (reg : ∀ r ∈ K, r ≠ 0) :
    ∃ U : Finset ℝ, U.card ≤ 2*K.card*D.card ∧ ∀ r ∈ K, ∀ d ∈ D, ∀ u : ℝ,
      r*((u+d)*(1-u)) = d → u ∈ U := by
  classical
  let fiber (p : ℝ × ℝ) (u : ℝ) := p.1*((u+p.2)*(1-u)) = p.2
  let root (p : ℝ × ℝ) := if h : ∃ x, fiber p x then h.choose else 0
  let cand (p : ℝ × ℝ) : Finset ℝ := {root p,1-p.2-root p}
  refine ⟨(K ×ˢ D).biUnion cand,?_,?_⟩
  · calc
      _ ≤ ∑ p ∈ K ×ˢ D, (cand p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ K ×ˢ D, 2 := sum_le_sum (fun _ _ => card_le_two)
      _ = _ := by simp; ring
  · intro r hr d hd u hu
    let p := (r,d)
    have ex : ∃ x, fiber p x := ⟨u,hu⟩
    have hx : fiber p (root p) := by simpa [root,ex] using ex.choose_spec
    apply mem_biUnion.mpr
    refine ⟨p,mem_product.mpr ⟨hr,hd⟩,?_⟩
    change u ∈ ({root p,1-d-root p} : Finset ℝ)
    simpa only [mem_insert,mem_singleton] using gap_fiber (reg r hr) hu hx

end GreenIteration.Ratio
#print axioms GreenIteration.Ratio.joint_parameters
