import Mathlib

/-! At a marked origin a cubic is determined by three homogeneous parts.
On the line (t,tm), divide by t³ and use the reciprocal radius a=1/t.
The equation becomes L(m)a²+Q(m)a+C(m)=0. -/
namespace PinnedTriples.Angular
open Polynomial Finset
open scoped Polynomial

abbrev Jets := degreeLT ℝ 2 × degreeLT ℝ 3 × degreeLT ℝ 4

noncomputable def reading (s a : ℝ) : Jets →ₗ[ℝ] ℝ where
  toFun f := f.1.val.eval s*a^2 + f.2.1.val.eval s*a + f.2.2.val.eval s
  map_add' f g := by simp; ring
  map_smul' r f := by simp; ring

noncomputable def constraints (D : Finset ℝ) (a b : ℝ → ℝ) : Submodule ℝ Jets :=
  ⨅ s ∈ D, LinearMap.ker (reading s (a s)) ⊓ LinearMap.ker (reading s (b s))

private theorem degree_bound {k : ℕ} (hk : 0 < k) (f : degreeLT ℝ k) : f.val.natDegree < k := by
  by_cases h : f.val = 0
  · simpa [h] using hk
  · exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp f.property)

theorem four_spoke_rank (D : Finset ℝ) (a b : ℝ → ℝ) (size : 4 ≤ D.card)
    (ne : ∀ s ∈ D, a s ≠ b s) :
    Module.finrank ℝ (constraints D a b) ≤ 2 := by
  classical
  let proj := (LinearMap.fst ℝ (degreeLT ℝ 2) (degreeLT ℝ 3 × degreeLT ℝ 4)).comp
    (constraints D a b).subtype
  have inj : Function.Injective proj := by
    intro f g eq
    have l : f.val.1 = g.val.1 := eq
    have vanish (s) (hs : s ∈ D) : f.val.2.1.val.eval s = g.val.2.1.val.eval s ∧
        f.val.2.2.val.eval s = g.val.2.2.val.eval s := by
      have h := f.property
      have h' := g.property
      simp only [constraints,Submodule.mem_iInf,Submodule.mem_inf,LinearMap.mem_ker] at h h'
      obtain ⟨u,v⟩ := h s hs
      obtain ⟨u',v'⟩ := h' s hs
      simp only [reading,LinearMap.coe_mk,AddHom.coe_mk,l] at u v u' v'
      have z : (f.val.2.1.val.eval s-g.val.2.1.val.eval s)*(a s-b s) = 0 := by
        linarith only [u,v,u',v']
      have q := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (ne s hs)))
      exact ⟨q,by rw [q] at u; linarith only [u,u']⟩
    have q := eq_of_natDegree_lt_card_of_eval_eq' f.val.2.1.val g.val.2.1.val D
      (fun s hs => (vanish s hs).1)
      ((max_lt (degree_bound (by decide) f.val.2.1) (degree_bound (by decide) g.val.2.1)).trans_le (by omega))
    have c := eq_of_natDegree_lt_card_of_eval_eq' f.val.2.2.val g.val.2.2.val D
      (fun s hs => (vanish s hs).2)
      ((max_lt (degree_bound (by decide) f.val.2.2) (degree_bound (by decide) g.val.2.2)).trans_le size)
    exact Subtype.ext (Prod.ext l (Prod.ext (Subtype.ext q) (Subtype.ext c)))
  calc
    _ ≤ Module.finrank ℝ (degreeLT ℝ 2) := LinearMap.finrank_le_finrank_of_injective inj
    _ = 2 := by simpa using (degreeLTEquiv ℝ 2).finrank_eq

end PinnedTriples.Angular
#print axioms PinnedTriples.Angular.four_spoke_rank
