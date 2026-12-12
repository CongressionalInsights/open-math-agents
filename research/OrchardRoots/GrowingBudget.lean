import WeightedSites

/-!
# Paying both terms of the incidence bound over increasing scales
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}

variable {M y z : ℕ}

def fee := (256:ℕ)^2 * (4+weight)

lemma region_cost (test : m*k ≤ 4*n ∨ m*k^3 ≤ weight*d*n^2) :
    k*(m*(256*k)^2) ≤ fee*(k*n*k + d*n^2) := by
  have q : m*k^3 ≤ (4+weight)*(k*n*k + d*n^2) := by
    rcases test with a|a
    · calc
        _ = m*k*k^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ a
        _ = 4*(k*n*k) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_right ..)
    rw [mul_assoc] at a
    exact a.trans (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left ..))
  rw [show k*(m*(256*k)^2) = 256^2*(m*k^3) by ring,fee,mul_assoc (256^2)]
  exact Nat.mul_le_mul_left _ q

def potential (n M d k : ℕ) := fee*((2*M-k)*n*k + 2*d*n^2)

lemma grow_cost (km : k ≤ M) (sm : z ≤ m*(256*k)^2+y)
    (test : m*k ≤ 4*n ∨ m*k^3 ≤ weight*d*n^2)
    (nextLevel : 256*k*y ≤ potential n M (128*d) (256*k)) :
    k*z ≤ potential n M d k := by
  have t : k*y ≤ fee*((2*M-256*k)*n*k + d*n^2) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
    rw [←mul_assoc]
    exact nextLevel.trans_eq (by unfold potential;ring)
  have less : k+(2*M-256*k) ≤ 2*M-k := by omega
  calc
    _ ≤ _ := Nat.mul_le_mul_left k sm
    _ = _ := mul_add ..
    _ ≤ _ := Nat.add_le_add (region_cost test) t
    _ = fee*((k+(2*M-256*k))*n*k + 2*d*n^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ less)) le_rfl)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.region_cost
#print axioms OrchardRoots.Shore.grow_cost
