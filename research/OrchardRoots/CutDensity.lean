import PencilCuts

/-!
# Choosing the density threshold before the source groups
-/

namespace OrchardRoots.Cuts
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Uniform near Listed few_listed Reads)
variable {M H : ℕ} {E : ℝ² → Finset ℝ²}

variable {ι : Type*} {f : Line → ι} {i : ι}

def rate (K H : ℕ) := 8*K*(H+1)

def cost (D : Tests (Fin r)) (C s : ℕ) := s + C*(2^r)*(Freeze.degree D)^2

variable {n w j : ℕ}

lemma budget (bound : cost D C s * (M+1)^r ≤ n) :
    s ≤ n ∧ C*(((2*M)^r * (Freeze.degree D)^2) * n) ≤ n^2 := by
  have one : 1 ≤ (M+1)^r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold cost at bound
  rw [add_mul] at bound
  constructor
  · exact (Nat.le_mul_of_pos_right s one).trans ((Nat.le_add_right ..).trans bound)
  calc
    _ = (C*2^r*(Freeze.degree D)^2 * M^r)*n := by rw [mul_pow];ring
    _ ≤ (C*2^r*(Freeze.degree D)^2 * (M+1)^r)*n := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ ≤ n^2 := by rw [sq n];exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans bound)

lemma density_arithmetic (np : 0 < n)
    (few : 8*K*s*j ≤ n)
    (h : rate K H*w ≤ 2*H*(n^2+n^2) + rate K H*(n*(j*2)*(2*s))) :
    K*w < n^2 := by
  apply lt_of_mul_lt_mul_left (a := 8*(H+1)) _ (Nat.zero_le _)
  calc
    _ = rate K H*w := by unfold rate;ring
    _ ≤ _ := h
    _ = 4*H*n^2 + (4*(H+1)*n)*(8*K*s*j) := by unfold rate;ring
    _ ≤ 4*H*n^2 + (4*(H+1)*n)*n :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ few)
    _ < 8*(H+1)*n^2 := by nlinarith [show 0 < n^2 by positivity]

lemma density_bound (u : Uniform D (rate K H) b s) (bp : 0 < b) (bs : b ≤ s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (a : A ⊆ T)
    (big : cost D (rate K H) s * (M+1)^r ≤ S.card)
    (few : 8*K*s*(A.image f).card ≤ S.card)
    (bound : ∀ q ∈ S, (E q).card ≤ M)
    (fits : ∀ l ∈ A, ∀ j ∈ A, y j = y l → f j = f l → x j ∈ E (x l))
    (dep : ∀ l ∈ A, (cuts A v h y x f l).card ≤ H) :
    K*A.card < S.card^2 := by
  obtain ⟨hi,small⟩ := budget big
  apply density_arithmetic (H := H) (bp.trans_le (bs.trans hi)) few
  exact (cut_count u bs cap p o le_rfl hi a bound fits dep).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl small)) le_rfl)

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.budget
#print axioms OrchardRoots.Cuts.density_bound
