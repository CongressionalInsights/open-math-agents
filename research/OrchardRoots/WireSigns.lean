import PlanarReach
import ZoneActive

/-!
# The convex two-color test at each wire, including equalities
-/

namespace OrchardRoots.Belt
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}


def region (f : Wires α) (A : Finset α) (s w : ℝ) :=
  A.filter fun p => w < f.value p s

def paint (f : Wires α) (A : Finset α) (x : ℝ²) := region f A (x 0) (x 1)

def spot (t w : ℝ) : ℝ² := WithLp.toLp 2 ![t,w]

lemma spot_paint (f : Wires α) (A : Finset α) (t w : ℝ) :
    paint f A (spot t w) = region f A t w := rfl

lemma paint_mem : p ∈ paint f A x ↔ p ∈ A ∧ x 1 < f.value p (x 0) := mem_filter

lemma inter (l : u ∈ segment ℝ x y) : paint f A x ∩ paint f A y ⊆ paint f A u := by
  intro p i
  obtain ⟨j,h⟩ := mem_inter.mp i
  obtain ⟨a,r⟩ := paint_mem.mp j
  have z := (paint_mem.mp h).2
  obtain ⟨s,t,sp,tp,v,rfl⟩ := l
  refine paint_mem.mpr ⟨a,?_⟩
  have lin : s*x 1 + t*y 1 < s*f.value p (x 0) + t*f.value p (y 0) := by
    rcases sp.eq_or_lt with e|e
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left r.le sp)
        (mul_lt_mul_of_pos_left z (by linarith))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left r e) (mul_le_mul_of_nonneg_left z.le tp)
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact lin.trans_eq (by unfold Wires.value; linear_combination f.offset p * v)

lemma union (l : u ∈ segment ℝ x y) : paint f A u ⊆ paint f A x ∪ paint f A y := by
  intro p i
  obtain ⟨s,t,sp,tp,v,rfl⟩ := l
  obtain ⟨a,h⟩ := paint_mem.mp i
  rw [mem_union,paint_mem,paint_mem]
  by_contra! e
  have lin := add_le_add (mul_le_mul_of_nonneg_left (e.1 a) sp) (mul_le_mul_of_nonneg_left (e.2 a) tp)
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h
  apply h.not_ge
  exact le_trans (le_of_eq (by unfold Wires.value; linear_combination -f.offset p * v)) lin

lemma convex (f : Wires α) (A : Finset α) : Reach.ConvexColors (paint f A) := by
  intro B
  apply convex_iff_segment_subset.mpr
  intro x ex y ey u l
  change paint f A x = B at ex
  change paint f A y = B at ey
  have h₁ := inter (f := f) (A := A) l
  have h₂ := union (f := f) (A := A) l
  rw [ex,ey,inter_self] at h₁
  rw [ex,ey,union_self] at h₂
  exact Subset.antisymm h₂ h₁

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.convex
