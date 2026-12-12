import GrowStep

/-!
# Converting a small unknown complement into complete recovery
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}


lemma last_busy (u : Piece S T m R B U)
    (small : 2*R*(B \ Y).card ≤ B.card) (l : 2*R ≤ L) :
    Busy B (U.filter (touches Y)) L := by
  intro p ep
  let X := (B \ Y).erase p
  let V := U.filter (free X)
  have sub : V ⊆ U.filter (touches Y) := by
    intro i ei
    obtain ⟨e,f⟩ := mem_filter.mp ei
    obtain ⟨q,w,d,b,_⟩ := Track.third_point (u.all _ e).1 p p
    have hit : q ∈ Y := by
      by_contra h
      exact f q (mem_erase.mpr ⟨b,mem_sdiff.mpr ⟨w,h⟩⟩) d
    exact mem_filter.mpr ⟨e,q,hit,d⟩
  have deg : (star U p).card ≤ (star (U.filter (touches Y)) p).card + (B \ Y).card :=
    (lost_at (fun _ i => (u.all _ i).1) (notMem_erase p (B \ Y))).trans
      (Nat.add_le_add (card_le_card (filter_subset_filter _ sub)) (card_erase_le ..))
  refine le_trans ?_ (Nat.mul_le_mul_right _ l)
  have t := (u.busy p ep).trans (Nat.mul_le_mul_left R deg)
  rw [mul_add] at t
  rw [mul_assoc] at small ⊢
  omega

def rounds (R H : ℕ) := 2*H*R*R

lemma rounds_ge (rp : 0 < R) (hp : 0 < H) : 2*R ≤ rounds R H := by
  unfold rounds
  exact (Nat.mul_le_mul_right R (Nat.le_mul_of_pos_right 2 hp)).trans
    (Nat.le_mul_of_pos_right _ rp)

lemma cut_mass (u : Piece S T m R B U) (y : Y ⊆ B)
    (lo : B.card ≤ H*Y.card) (high : B.card ≤ 2*R*(B \ Y).card) :
    2*B.card^2 ≤ rounds R H*(across U Y (B \ Y)).card := by
  have bp := card_pos.mpr u.nonempty
  have yp := card_pos.mp (Nat.pos_of_mul_pos_left (bp.trans_le lo))
  have zp := card_pos.mp (Nat.pos_of_mul_pos_left (bp.trans_le high))
  have cut := u.expand y yp zp
  calc
    _ ≤ 2*((H*Y.card)*(2*R*(B \ Y).card)) :=
      Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul lo high)
    _ = (2*H*R)*(2*Y.card*(B \ Y).card) := by ring
    _ ≤ (2*H*R)*(R*(across U Y (B \ Y)).card) := Nat.mul_le_mul_left _ cut
    _ = _ := by unfold rounds;ring

lemma progress (reg : Works L t D) (lp : 0 < L) (sz : L*t ≤ B.card)
    (u : Piece S T m R B U) (cap : NonCollinearFor 5 (B : Set ℝ²))
    (c : L = rounds R H) (a : 2*R ≤ L) (y : Y ⊆ B) (lo : B.card ≤ H*Y.card) :
    B ⊆ step D Y ∨ B.card ≤ L*((B \ Y) ∩ step D Y).card := by
  rcases le_total (2*R*(B \ Y).card) B.card with j|j
  · refine Or.inl (busy_step reg ((Nat.le_mul_of_pos_left _ lp).trans sz)
      cap Subset.rfl ?_ (last_busy u j a) y (fun _ e => (mem_filter.mp e).2))
    exact fun l e => ⟨(u.all _ (mem_filter.mp e).1).1,fun _ h _ => h⟩
  refine Or.inr (step_gain (N := across U Y (B \ Y)) reg lp sz u.nonempty cap
    (fun _ e => (u.all _ (mem_filter.mp e).1).1) y (fun _ e => (mem_filter.mp e).2) ?_)
  exact c.symm ▸ cut_mass u y lo j

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.last_busy
#print axioms OrchardRoots.Broad.cut_mass
#print axioms OrchardRoots.Broad.progress
