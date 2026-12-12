import LightKeys

/-!
# A uniform numerical threshold for ordering errors
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {S : Finset β} {T U : Finset α}
    {y : α → β} {B A : α → ℕ} {d g h k m n C J K : ℕ} {j l : α}

def loss (C J : ℕ) := 96*C*J

lemma cut_size (jp : 0 < J) (cp : 0 < C) (large : loss C J * (J+1) ≤ n)
    (error : loss C J*d ≤ n) :
    ∃ k g : ℕ, 0 < k ∧ d ≤ k ∧ J ≤ g ∧ g = 96*C*k ∧ J*g ≤ n ∧ n < 2*J*g := by
  let k := n/loss C J
  let g := 96*C*k
  have p : 0 < loss C J := by unfold loss;positivity
  have kl : J+1 ≤ k := (Nat.le_div_iff_mul_le p).mpr ((mul_comm ..).le.trans large)
  have kg : k ≤ g := Nat.le_mul_of_pos_left _ (by positivity)
  have kp : 0 < k := by omega
  refine ⟨k,g,kp,(Nat.le_div_iff_mul_le p).mpr ((mul_comm ..).le.trans error),by omega,rfl,?_,?_⟩
  · rw [show J*g = loss C J*k by unfold loss g;ring]
    exact Nat.mul_div_le ..
  have w := Nat.lt_mul_div_succ n p
  rw [show 2*J*g = loss C J*(2*k) by unfold loss g;ring]
  exact w.trans_le (Nat.mul_le_mul_left _ (show k+1 ≤ 2*k by omega))

lemma balance (jp : 0 < J) (cp : 0 < C) (kp : 0 < k)
    (dk : d ≤ k) (fg : g = 96*C*k) (ng : J*g ≤ n)
    (p : k*m ≤ k*(n*(2*J+1)*d+2*(n*(2*J+1))*k) + h)
    (w : (192*C^2)*h < n^2*g) : C*m < n^2 := by
  have q : C*(n*(2*J+1)*d+2*(n*(2*J+1))*k)*2 ≤ n^2 := by
    calc
      _ ≤ C*(n*(3*J)*k+2*(n*(3*J))*k)*2 := by
        have : 2*J+1 ≤ 3*J := by omega
        gcongr
      _ = n*(J*(18*C*k)) := by ring
      _ ≤ n*(J*g) := by rw [fg]; gcongr;omega
      _ ≤ n^2 := by rw [sq];gcongr
  have u : 2*C*h < k*n^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 96*C by omega)
    rw [show 96*C*(2*C*h) = 192*C^2*h by ring]
    exact w.trans_eq (by rw [fg];ring)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*k by omega)
  calc
    2*k*(C*m) = 2*C*(k*m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (2*C) p
    _ = k*(C*(n*(2*J+1)*d+2*(n*(2*J+1))*k)*2)+2*C*h := by ring
    _ < _ := (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left k q) u).trans_eq (by ring)

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.cut_size
#print axioms OrchardRoots.Vista.balance
