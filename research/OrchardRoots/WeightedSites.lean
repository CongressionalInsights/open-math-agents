import DualSampling

/-!
# Incidences when each edge has a short list of incompatible continuations
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}
variable {Z : Sheet α β ι} {L : Finset β}

def threshold : ℕ := 384*64

def weight : ℕ := 768^2*64*16

lemma absorb (ok : Valid Z) (rp : 0 < r) (bp : 0 < b)
    (localMax : 2*Z.clashes.card ≤ b*Z.edges.card)
    (remote : Z.cuts.card ≤ 4*n^2) :
    b*r^2*Z.edges.card ≤ 96*b^2*r^3*Z.sites.card + 8*n^2 := by
  have w := Nat.mul_le_mul_left 2 (ok.sample bp rp)
  have a : 2*(r^2*Z.clashes.card) ≤ b*r^2*Z.edges.card := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ localMax).trans_eq (by ring)
  rw [mul_add,mul_add,show 2*(48*b^2*r^3*Z.sites.card) =
    96*b^2*r^3*Z.sites.card by ring] at w
  omega

lemma at_rate (positive : 0 < b) (rich : 384*b ≤ k) (cost : 4*n ≤ m*k)
    (covered : m*k ≤ n+d)
    (emp : ∀ r : ℕ, 0 < r → b*r^2*d ≤ 96*b^2*r^3*m + 8*n^2) :
    m*k^3 ≤ 768^2*b*16*n^2 := by
  let r := k/(384*b)
  have p : 0 < 384*b := by positivity
  have rp : 0 < r := Nat.div_pos rich p
  have budget : 384*b*r ≤ k := Nat.mul_div_le ..
  have bound : k ≤ 768*b*r := by
    have v := Nat.lt_mul_div_succ k p
    rw [show 768*b*r = (384*b)*(2*r) by ring]
    exact v.le.trans (Nat.mul_le_mul_left _ (show r+1 ≤ 2*r by omega))
  have old := Nat.mul_le_mul_left (b*r^2) covered
  rw [mul_add] at old
  have paid := emp r rp
  have cheap : 4*(96*b^2*r^3*m) ≤ b*r^2*(m*k) := by
    rw [show 4*(96*b^2*r^3*m) = b*r^2*(m*(384*b*r)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ budget)
  have thin : 4*(b*r^2*n) ≤ b*r^2*(m*k) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ cost
  have all : b*r^2*(m*k) ≤ 16*n^2 := by omega
  calc
    m*k^3 = (m*k)*k^2 := by ring
    _ ≤ (m*k)*(768*b*r)^2 := by gcongr
    _ = (768^2*b)*(b*r^2*(m*k)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ all).trans_eq (by ring)

theorem Valid.weighted (ok : Valid Z) (dp : 0 < d) (rich : threshold*d ≤ k)
    (cover : Z.sites.card*k ≤ n+Z.edges.card)
    (localMax : Z.clashes.card ≤ 32*d*Z.edges.card) (remote : Z.cuts.card ≤ 4*n^2) :
    Z.sites.card*k ≤ 4*n ∨ Z.sites.card*k^3 ≤ weight*d*n^2 := by
  by_cases s : Z.sites.card*k ≤ 4*n
  · exact .inl s
  have too : 2*Z.clashes.card ≤ 64*d*Z.edges.card :=
    (Nat.mul_le_mul_left 2 localMax).trans_eq (by ring)
  right
  rw [show weight*d = 768^2*(64*d)*16 by unfold weight;ring]
  exact at_rate (by positivity) (by rwa [← mul_assoc]) (le_of_not_ge s) cover
    (fun _ rp => absorb ok rp (by positivity) too remote)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.Valid.weighted
