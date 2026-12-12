import TriangleRatios

/-!
# Reducing any collinear transversal of three sides to an agreement
-/

namespace OrchardRoots.Menelaus
open Finset
open scoped Classical
noncomputable section

open Motion (wedge wedge_smul wedge_smul')
open Spatial (Plane)
variable {a b c p q z : Plane} {s t α β : ℝ}
variable {A B : Finset Plane} {k n C M K : ℕ}

def Side (a b p : Plane) := a ≠ p ∧ b ≠ p ∧ p ∈ line[ℝ,a,b]

def Cut (a b c p q z : Plane) :=
  b ≠ c ∧ a ∉ line[ℝ,b,c] ∧ Side a b p ∧ Side a c q ∧ Side b c z ∧ z ∈ line[ℝ,p,q]

lemma det0 (e : z ∈ line[ℝ,p,q]) : wedge (p-z) (q-z) = 0 := by
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp e
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,wedge,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

lemma Cut.away (e : Cut a b c p q z) : wedge (a-z) (b-z) ≠ 0 := by
  intro t
  have l := e.2.2.2.2.1
  have g : wedge (b-a) (z-a) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at t ⊢
    linear_combination t
  obtain ⟨u,r⟩ := Motion.det_line l.1 g
  have f : line[ℝ,b,z] = line[ℝ,b,c] := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (left_mem_affineSpan_pair ..) l.2.2 l.1
  exact e.2.1 (f.le (r.symm ▸ Motion.affine_mem b z u))

lemma Cut.agrees (e : Cut a b c p q z) {s t : Plane → ℝ}
    (u : s b = weight a b p) (v : t c = weight a c q)
    (ib : b ∈ A) (ic : c ∈ A) (iz : z ∈ A) : (b,c) ∈ Spatial.agreements A s t := by
  have away := e.away
  obtain ⟨i,_,⟨ap,bp,l⟩,⟨aq,cq,m⟩,⟨_,_,n⟩,j⟩ := e
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ib,ic⟩,i,z,iz,?_⟩
  change s b • (b-z) = t c • (c-z)
  rw [u,v]
  exact identity away (det0 n) (det0 j) (weight_ok ap bp l) (weight_ok aq cq m)

def choices (A : Finset Plane) (a b : Plane) := A.filter fun p => Side a b p

lemma choice_bound (cap : Capped A k) (a b : Plane) : (choices A a b).card ≤ k := by
  refine cap _ (filter_subset ..) a (b-a) ?_
  intro p e
  obtain ⟨r,h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp e).2.2.2
  exact ⟨r,by rw [←h,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm]⟩

end
end OrchardRoots.Menelaus

#print axioms OrchardRoots.Menelaus.det0
#print axioms OrchardRoots.Menelaus.Cut.away
#print axioms OrchardRoots.Menelaus.Cut.agrees
#print axioms OrchardRoots.Menelaus.choice_bound
