import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace Erdos101PolarCarriers
open scoped Classical

/-- In a chord basis of two isotropic vectors, the partners of the projective
involution fixing those vectors are orthogonal for the conic form. -/
theorem polar_partner {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (u v : V) (s t z : K)
    (hu : B u u = 0) (hv : B v v = 0) (hs : B u v = B v u) :
    B (s • u + t • v) (z • (s • u - t • v)) = 0 := by
  simp only [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hu, hv, hs]
  ring

/-- Each carrier has four marks. At each mark a partner belongs to a list of
size at most four, and the partner determines the carrier. In the plane, the
list consists of the other marked points on the polar of the given mark. -/
theorem linear_bound {V E : Type*} [DecidableEq E]
    (W : Finset V) (F : Finset E) (on : E → V → Prop) [DecidableRel on]
    (join : V → V → E) (partners : V → Finset V)
    (hfour : ∀ e ∈ F, 4 ≤ (W.filter (on e)).card)
    (hcap : ∀ p ∈ W, (partners p).card ≤ 4)
    (hw : ∀ e ∈ F, ∀ p ∈ W, on e p → ∃ q ∈ partners p, join p q = e) :
    F.card ≤ W.card := by
  classical
  have at_mark (p : V) (hp : p ∈ W) : (F.bipartiteBelow on p).card ≤ 4 := by
    have sub : F.bipartiteBelow on p ⊆ (partners p).image (join p) := by
      intro e he
      obtain ⟨hf, hpe⟩ := (Finset.mem_bipartiteBelow on).mp he
      exact Finset.mem_image.mpr (hw e hf p hp hpe)
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (hcap p hp))
  have hc := Finset.card_mul_le_card_mul on (s := F) (t := W)
    (m := 4) (n := 4) (fun e he => hfour e he) at_mark
  omega

private theorem pair_span {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (u v : V) (s t z : K) (hs : s ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0) :
    Submodule.span K {s • u + t • v, z • (s • u - t • v)} = Submodule.span K {u,v} := by
  let A : Submodule K V := Submodule.span K {s • u + t • v, z • (s • u - t • v)}
  let C : Submodule K V := Submodule.span K {u,v}
  have hu : u ∈ C := Submodule.subset_span (by simp)
  have hv : v ∈ C := Submodule.subset_span (by simp)
  have hp : s • u + t • v ∈ A := Submodule.subset_span (by simp)
  have hq : z • (s • u - t • v) ∈ A := Submodule.subset_span (by simp)
  have hq' := (A.smul_mem_iff hz).mp hq
  have hsum : (s • u + t • v) + (s • u - t • v) = (2 : K) • (s • u) := by rw [two_smul]; abel
  have hdiff : (s • u + t • v) - (s • u - t • v) = (2 : K) • (t • v) := by rw [two_smul]; abel
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  apply le_antisymm
  · apply Submodule.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨C.add_mem (C.smul_mem _ hu) (C.smul_mem _ hv),
      C.smul_mem _ (C.sub_mem (C.smul_mem _ hu) (C.smul_mem _ hv))⟩
  · apply Submodule.span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(A.smul_mem_iff hs).mp ((A.smul_mem_iff h2).mp (hsum ▸ A.add_mem hp hq')),
      (A.smul_mem_iff ht).mp ((A.smul_mem_iff h2).mp (hdiff ▸ A.sub_mem hp hq'))⟩

/-- In homogeneous coordinates, a conic meeting every carrier in the two
fixed points of its marking involution can certify at most W.card carriers.
In the plane V has dimension three and each representative of W is normalized
in one affine chart. The cap counts marks on homogeneous projective lines. -/
theorem conic_bound {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (W : Finset V) (F : Finset (Submodule K V)) (B : V →ₗ[K] V →ₗ[K] K)
    (hsym : ∀ u v, B u v = B v u) (hnonsing : ∀ p ∈ W, B p ≠ 0)
    (hcap : ∀ f : V →ₗ[K] K, f ≠ 0 → (W.filter (fun p => f p = 0)).card ≤ 4)
    (hfour : ∀ L ∈ F, 4 ≤ (W.filter (fun p => p ∈ L)).card)
    (hpoles : ∀ L ∈ F, ∃ u v, L = Submodule.span K {u,v} ∧ B u u = 0 ∧ B v v = 0 ∧
      ∀ p ∈ W, p ∈ L → ∃ s t z : K, s ≠ 0 ∧ t ≠ 0 ∧ z ≠ 0 ∧
        p = s • u + t • v ∧ z • (s • u - t • v) ∈ W) :
    F.card ≤ W.card := by
  classical
  apply linear_bound W F (fun L p => p ∈ L) (fun p q => Submodule.span K {p,q})
    (fun p => W.filter (fun q => B p q = 0)) hfour
  · exact fun p hp => hcap (B p) (hnonsing p hp)
  · intro L hL p hp hpL
    obtain ⟨u,v,hspan,hu,hv,hpartners⟩ := hpoles L hL
    obtain ⟨s,t,z,hs,ht,hz,rfl,hq⟩ := hpartners p hp hpL
    exact ⟨_, Finset.mem_filter.mpr ⟨hq, polar_partner B u v s t z hu hv (hsym u v)⟩,
      (pair_span u v s t z hs ht hz).trans hspan.symm⟩
end Erdos101PolarCarriers
