import Mathlib

/-! Equal-sized classes whose complete pair sums stay in a third class are
translates of one finite subgroup. This applies to the cubic chord law. -/
namespace CubicGridCosets
open scoped Classical

theorem saturated_sum_classes {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) (a b : G) (ha : a ∈ A) (hb : b ∈ B)
    (hAB : A.card = B.card) (hBC : B.card = C.card)
    (hsum : ∀ x ∈ A, ∀ y ∈ B, x+y ∈ C) :
    ∃ H : AddSubgroup G, (H : Set G).Finite ∧
      (∀ x, x ∈ A ↔ x-a ∈ H) ∧ (∀ y, y ∈ B ↔ y-b ∈ H) ∧
      (∀ z, z ∈ C ↔ z-(a+b) ∈ H) := by
  classical
  have translate (x) (hx : x ∈ A) : B.image (fun y => x+y) = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact hsum x hx y hy
    · rw [Finset.card_image_of_injective _ (add_right_injective x), hBC]
  let S := B.image (fun y => y-b)
  have inS (x) : x ∈ S ↔ x+b ∈ B := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa using hy
    · intro h
      exact Finset.mem_image.mpr ⟨x+b,h,add_sub_cancel_right ..⟩
  have inC (z) : z ∈ C ↔ z-a ∈ B := by
    rw [← translate a ha]
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa using hy
    · intro h
      exact Finset.mem_image.mpr ⟨z-a,h,by abel⟩
  have eqS : A.image (fun x => x-a) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      apply (inS _).mpr
      convert (inC _).mp (hsum x hx b hb) using 1; abel
    · dsimp [S]
      simp only [Finset.card_image_of_injective _ (show Function.Injective (fun x : G => x-b) from sub_left_injective),
        Finset.card_image_of_injective _ (show Function.Injective (fun x : G => x-a) from sub_left_injective),hAB]
      omega
  have zeroS : 0 ∈ S := (inS 0).mpr (by simpa using hb)
  have closed {x y : G} (hx : x ∈ S) (hy : y ∈ S) : x+y ∈ S := by
    rw [← eqS] at hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    apply (inS _).mpr
    convert (inC _).mp (hsum z hz (y+b) ((inS _).mp hy)) using 1; abel
  have inverse {x : G} (hx : x ∈ S) : -x ∈ S := by
    have eq : S.image (fun y => x+y) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact closed hx hy
      · rw [Finset.card_image_of_injective _ (add_right_injective x)]
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp (eq.symm ▸ zeroS)
    have he : -x = y := by rw [← add_eq_zero_iff_neg_eq]; exact hyx
    exact he ▸ hy
  let H : AddSubgroup G := { carrier := S, zero_mem' := zeroS, add_mem' := closed, neg_mem' := inverse }
  refine ⟨H,S.finite_toSet,?_,?_,?_⟩
  · intro x
    change x ∈ A ↔ x-a ∈ S
    rw [← eqS]
    constructor
    · exact Finset.mem_image_of_mem _
    · intro h
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      exact sub_left_injective he ▸ hy
  · intro y
    change y ∈ B ↔ y-b ∈ S
    rw [inS,sub_add_cancel]
  · intro z
    change z ∈ C ↔ z-(a+b) ∈ S
    rw [inC,inS]
    rw [sub_add_eq_sub_sub,sub_add_cancel]

#print axioms saturated_sum_classes
end CubicGridCosets
