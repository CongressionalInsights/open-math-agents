import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite pair-counting bridge for lists assigned to the points of a linear
incidence structure. The application takes the objects to be four-point lines
and the labels to be real cross-ratios. -/
namespace Erdos101ListCapture
open scoped BigOperators

theorem pair_card {V E : Type*} [DecidableEq E] (join : V × V → E)
    (P : Finset V) (F : Finset E)
    (h : ∀ e ∈ F, ∃ p ∈ P, ∃ q ∈ P, join (p,q) = e) :
    F.card ≤ P.card^2 := by
  have sub : F ⊆ (P ×ˢ P).image join := by
    intro e he
    obtain ⟨p,hp,q,hq,eqn⟩ := h e he
    exact Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr ⟨hp,hq⟩, eqn⟩
  calc
    F.card ≤ _ := Finset.card_le_card sub
    _ ≤ (P ×ˢ P).card := Finset.card_image_le
    _ = P.card^2 := by rw [Finset.card_product, pow_two]

theorem scaled_class (k e n h : ℕ) (hc : k^2*e ≤ n^2) (hp : e ≤ h^2) :
    k*e ≤ n*h := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    (k*e)^2 = (k^2*e)*e := by simp only [pow_two]; ac_rfl
    _ ≤ n^2*h^2 := Nat.mul_le_mul hc hp
    _ = (n*h)^2 := by simp only [pow_two]; ac_rfl

theorem large_class {I V E : Type*} [DecidableEq E] (join : V × V → E)
    (R : Finset I) (P : I → Finset V) (F : I → Finset E) (K n : ℕ)
    (hn : 0 < n) (hbudget : (∑ r ∈ R, (P r).card) ≤ K*n)
    (hmass : n^2 ≤ K*∑ r ∈ R, (F r).card)
    (hw : ∀ r ∈ R, ∀ e ∈ F r, ∃ p ∈ P r, ∃ q ∈ P r, join (p,q) = e) :
    ∃ r ∈ R, n^2 < (K*K+1)^2 * (F r).card := by
  classical
  by_contra habs
  let k := K*K+1
  have bound (r : I) (hr : r ∈ R) : k*(F r).card ≤ n*(P r).card := by
    apply scaled_class
    · exact Nat.le_of_not_gt (fun h => habs ⟨r,hr,h⟩)
    · exact pair_card join (P r) (F r) (hw r hr)
  have hs : k*(∑ r ∈ R, (F r).card) ≤ n*(∑ r ∈ R, (P r).card) := by
    simpa only [Finset.mul_sum] using Finset.sum_le_sum bound
  have hf : k*n^2 ≤ (K*K)*n^2 := by
    calc
      k*n^2 ≤ k*(K*(∑ r ∈ R, (F r).card)) := Nat.mul_le_mul_left _ hmass
      _ = K*(k*(∑ r ∈ R, (F r).card)) := by ac_rfl
      _ ≤ K*(n*(∑ r ∈ R, (P r).card)) := Nat.mul_le_mul_left _ hs
      _ ≤ K*(n*(K*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbudget)
      _ = _ := by simp only [pow_two]; ac_rfl
  have hpos : 0 < n^2 := Nat.pow_pos hn
  dsimp [k] at hf
  rw [Nat.add_mul, Nat.one_mul] at hf
  omega
end Erdos101ListCapture
