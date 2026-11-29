import Mathlib

/-! A certificate that ten points chosen independently on ten prescribed
distinct carriers can impose independent cubic evaluation conditions. Group
the carriers in blocks 4,3,2,1 and cut each block by its own vertical line.
The Newton expansion in x has coefficient degrees 3,2,1,0 in y. -/
namespace PinnedTriples.PrivateMarks
open Finset Polynomial
open scoped Polynomial

def value (a b c : ℝ) (f g h : ℝ[X]) (k x y : ℝ) :=
  f.eval y + (x-a)*(g.eval y + (x-b)*(h.eval y + (x-c)*k))

theorem triangular_unisolvence (a b c d : ℝ) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c)
    (Y₀ Y₁ Y₂ : Finset ℝ) (y₃ : ℝ) (n₀ : 4 ≤ Y₀.card) (n₁ : 3 ≤ Y₁.card) (n₂ : 2 ≤ Y₂.card)
    (f g h : ℝ[X]) (k : ℝ) (df : f.natDegree ≤ 3) (dg : g.natDegree ≤ 2) (dh : h.natDegree ≤ 1)
    (row₀ : ∀ y ∈ Y₀, value a b c f g h k a y = 0)
    (row₁ : ∀ y ∈ Y₁, value a b c f g h k b y = 0)
    (row₂ : ∀ y ∈ Y₂, value a b c f g h k c y = 0)
    (row₃ : value a b c f g h k d y₃ = 0) :
    f = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 := by
  have hf := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f Y₀
    (fun y hy => by simpa [value] using row₀ y hy) (by omega)
  have hg := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' g Y₁
    (fun y hy => by simpa [value,hf,sub_ne_zero.mpr ba] using row₁ y hy) (by omega)
  have hh := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' h Y₂
    (fun y hy => by simpa [value,hf,hg,sub_ne_zero.mpr ca,sub_ne_zero.mpr cb] using row₂ y hy)
    (by omega)
  exact ⟨hf,hg,hh,by simpa [value,hf,hg,hh,sub_ne_zero.mpr da,sub_ne_zero.mpr db,sub_ne_zero.mpr dc] using row₃⟩

end PinnedTriples.PrivateMarks
#print axioms PinnedTriples.PrivateMarks.triangular_unisolvence
