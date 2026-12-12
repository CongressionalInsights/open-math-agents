import TwoClocks

/-!
# A linear budget for the joint observations at each point
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open Sweep

variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {z : P → ℕ → ℕ} {m n k i j : ℕ}

lemma arrivals_le (cap : Limited A f k) (mp : 0 < m) (ma : m ≤ A.card)
    (s : Once f) (n : ℕ) :
    (arrivals A f m n).card*m ≤ 5*(3*k+1)*A.card^2 := by
  have t : (arrivals A f m n).card ≤ (boxes A f m n).card*((3*k+1)*m) := by
    refine card_biUnion_le.trans ((sum_le_sum
      (fun b _ => card_image_le.trans (pool_le cap mp n b))).trans ?_)
    rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ t).trans ?_
  calc
    _ = (3*k+1)*((boxes A f m n).card*m^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (boxes_le mp ma s n)).trans_eq (by ring)

lemma bands_le {p : P} (hp : p ∈ A) (ok : Meter A z) (mp : 0 < m) (n s : ℕ) :
    (bands A f z m n p s).card ≤ 3 := by
  rcases (bands A f z m n p s).eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  let a := rank A f i p / m
  have cover : bands A f z m n p s ⊆ Ico (a-1) (a+2) := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have u := consecutive_bands ok hp mp eq
    have v := consecutive_bands ok hp mp eq.symm
    rw [mem_Ico]
    exact ⟨Nat.sub_le_iff_le_add.mpr u,Nat.lt_succ_of_le v⟩
  exact (card_le_card cover).trans (by rw [Nat.card_Ico];omega)

lemma locations_le (ok : Meter A z) (mp : 0 < m) (ma : m ≤ A.card) (n : ℕ) :
    (locations A f z m n).card*m ≤ 9*A.card^2 := by
  let e := 2*A.card/m+1
  have t : (locations A f z m n).card ≤ A.card*(e*3) := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => e*3) (fun p hp =>
      card_biUnion_le.trans ((sum_le_sum (fun s _ =>
        card_image_le.trans (bands_le hp ok mp n s))).trans ?_))).trans ?_)
    · rw [sum_const,smul_eq_mul,card_range]
    rw [sum_const,smul_eq_mul]
  have a : m*e ≤ 3*A.card := by
    unfold e
    rw [mul_add,mul_one]
    have := Nat.mul_div_le (2*A.card) m
    omega
  refine (Nat.mul_le_mul_right _ t).trans ?_
  calc
    _ = A.card * 3 * (m * e) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ a).trans_eq (by ring)

theorem stamp_count (cap : Limited A f k) (mp : 0 < m) (ma : m ≤ A.card)
    (s : Once f) (ok : Meter A z) (n : ℕ) :
    (stamps A f z m n).card*m ≤ (5*(3*k+1)+9)*A.card^2 := by
  refine (Nat.mul_le_mul_right _ (two_clocks ok s m n)).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add (arrivals_le cap mp ma s n) (locations_le ok mp ma n)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.stamp_count
