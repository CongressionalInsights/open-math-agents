import Mathlib

/-! Rounding the additive law on an almost-complete finite group table.
The source group can be noncommutative. -/
namespace TwoHit
open Finset
open scoped Classical

theorem table_stability {G H : Type*} [Group G] [Fintype G] [AddCommGroup H]
    (f : G → H) :
    let bad (x : G) := univ.filter fun y => f (x*y) ≠ f x + f y
    let b := ∑ x : G, (bad x).card
    let n := Fintype.card G
    6*b < n^2 → ∃ φ : G → H, (∀ x z, φ (x*z) = φ x + φ z) ∧
      ∀ x, n*(univ.filter fun y => f (x*y)-f y ≠ φ x).card ≤ 2*b := by
  classical
  intro bad b n rare
  have np : 0 < n := Fintype.card_pos
  let err (x : G) (v : H) := univ.filter fun y => f (x*y)-f y ≠ v
  have fit (x : G) : ∃ v, n*(err x v).card ≤ 2*b := by
    let cost (y : G) := (bad y).card + (bad (x*y)).card
    obtain ⟨u,_,minimal⟩ := exists_min_image (univ : Finset G) cost univ_nonempty
    have total : ∑ y, cost y = 2*b := by
      have shift := Equiv.sum_comp (Equiv.mulLeft x) (fun w => (bad w).card)
      change (∑ y : G, (bad (x*y)).card) = b at shift
      simp only [cost,sum_add_distrib,shift]
      change b+b = 2*b
      omega
    have least : n*cost u ≤ 2*b := by
      rw [← total]
      simpa [n] using sum_le_sum minimal
    refine ⟨f (x*u)-f u,?_⟩
    have cover : (err x (f (x*u)-f u)).card ≤ (bad u ∪ bad (x*u)).card := by
      apply card_le_card_of_injOn (fun y => u⁻¹*y)
      · intro y hy
        have wrong := (mem_filter.mp hy).2
        by_contra no
        have failed (w z : G) (hn : z ∉ bad w) : f (w*z) = f w + f z := by
          by_contra neq
          exact hn (mem_filter.mpr ⟨mem_univ _,neq⟩)
        have h1 := failed u (u⁻¹*y) (fun h => no (mem_union_left _ h))
        have h2 := failed (x*u) (u⁻¹*y) (fun h => no (mem_union_right _ h))
        simp only [mul_inv_cancel_left,mul_assoc] at h1 h2
        apply wrong
        rw [h2,h1]
        abel
      · exact fun _ _ _ _ h => mul_left_cancel h
    exact (Nat.mul_le_mul_left n (cover.trans (card_union_le ..))).trans least
  choose φ bound using fit
  have small (x : G) : 3*(err x (φ x)).card < n := by
    apply Nat.lt_of_mul_lt_mul_left (a := n)
    calc
      n*(3*(err x (φ x)).card) = 3*(n*(err x (φ x)).card) := by ring
      _ ≤ 3*(2*b) := Nat.mul_le_mul_left 3 (bound x)
      _ < n*n := by simpa [pow_two,←Nat.mul_assoc] using rare
  refine ⟨φ,?_,bound⟩
  intro x z
  let D := (err x (φ x)).map (Equiv.mulLeft z).symm.toEmbedding
  have allsmall : (err (x*z) (φ (x*z)) ∪ err z (φ z) ∪ D).card < n := by
    have sz : D.card = (err x (φ x)).card := card_map ..
    have sub := (card_union_le (err (x*z) (φ (x*z)) ∪ err z (φ z)) D).trans
      (Nat.add_le_add_right (card_union_le ..) D.card)
    have hx := small x
    have hz := small z
    have hxz := small (x*z)
    omega
  obtain ⟨y,_,good⟩ := exists_mem_notMem_of_card_lt_card (show
    (err (x*z) (φ (x*z)) ∪ err z (φ z) ∪ D).card < (univ : Finset G).card from allsmall)
  have val (w t : G) (clean : t ∉ err w (φ w)) : f (w*t)-f t = φ w := by
    by_contra neq
    exact clean (mem_filter.mpr ⟨mem_univ _,neq⟩)
  have h₁ := val (x*z) y (fun h => good (mem_union_left _ (mem_union_left _ h)))
  have h₂ := val z y (fun h => good (mem_union_left _ (mem_union_right _ h)))
  have h₃ := val x (z*y) (by
    intro h
    apply good
    exact mem_union_right _ (mem_map.mpr ⟨z*y,h,(Equiv.mulLeft z).symm_apply_apply y⟩))
  rw [mul_assoc] at h₁
  rw [← h₁,← h₂,← h₃]
  abel
end TwoHit
#print axioms TwoHit.table_stability
