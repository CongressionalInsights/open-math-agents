import ExpandSupport

/-!
# Every nontrivial cut has many actual crossing lines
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


lemma crossing_cover (U : Finset Line) (Y Z : Finset ℝ²) :
    U.card ≤ (missed U Y).card + (missed U Z).card + (across U Y Z).card := by
  have h : U ⊆ missed U Y ∪ missed U Z ∪ across U Y Z := by
    intro l i
    simp only [missed,across,mem_union,mem_filter,i,true_and]
    tauto
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) le_rfl))

lemma Piece.expand (u : Piece S T m R B U) (y : Y ⊆ B) (e : Y.Nonempty)
    (d : (B \ Y).Nonempty) :
    2*Y.card*(B \ Y).card ≤ R*(across U Y (B \ Y)).card := by
  let Z := B \ Y
  have eq : Z.card + Y.card = B.card := card_sdiff_add_card_eq_card y
  have ly : Y.card < B.card := by
    have t : 0 < Z.card := card_pos.mpr d
    omega
  have lz : Z.card < B.card := by
    have t := card_pos.mpr e
    omega
  have b : R*(missed U Y).card ≤ bill m Z :=
    u.least _ sdiff_subset _ (filter_subset ..) (leftover u.all u.subset Y) lz
  have g : supports S Y (missed U Z) := by
    have k : B \ Z = Y := Finset.sdiff_sdiff_eq_self y
    have a := leftover u.all u.subset Z
    rwa [k] at a
  have a := u.least _ y (missed U Z) (filter_subset ..) g ly
  have l := u.mass.trans (Nat.mul_le_mul_left R (crossing_cover U Y Z))
  rw [mul_add,mul_add] at l
  have total : bill m B = bill m Z + bill m Y + 2*Y.card*Z.card := by
    unfold bill
    rw [← eq]
    ring
  rw [total] at l
  change 2*Y.card*Z.card ≤ R*(across U Y Z).card
  omega

lemma Piece.busy_cost (u : Piece S T m R B U) (e : p ∈ B) :
    m+B.card ≤ R*(star U p).card := by
  let V := U.filter fun l => p ∉ l
  have c : (B.erase p).card + 1 = B.card := card_erase_add_one e
  have f : V = missed U {p} := by
    ext
    simp [V,missed,touches]
  have g : supports S (B.erase p) V := by
    rw [f,←sdiff_singleton_eq_erase]
    exact leftover u.all u.subset _
  have sm := u.least _ (erase_subset p B) V (filter_subset ..) g (by omega)
  have diff : (star U p).card + V.card = U.card := card_filter_add_card_filter_not _
  have h := u.mass
  rw [←diff,mul_add] at h
  have t : m+B.card + bill m (B.erase p) ≤ bill m B := by
    unfold bill
    rw [← c]
    nlinarith
  omega

lemma Piece.busy (u : Piece S T m R B U) : Busy B U R :=
  fun _ e => (Nat.le_add_left ..).trans (u.busy_cost e)

lemma Piece.large (u : Piece S T m R B U) : m ≤ R*B.card := by
  obtain ⟨p,e⟩ := u.nonempty
  have l := pencil_bound (S := B) (A := U) (fun _ k => (u.all _ k).1) e
  change 3*(star U p).card ≤ B.card-1 at l
  exact (Nat.le_add_right ..).trans ((u.busy_cost e).trans (Nat.mul_le_mul_left _ (by omega)))

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.Piece.expand
#print axioms OrchardRoots.Broad.Piece.busy_cost
#print axioms OrchardRoots.Broad.Piece.large
