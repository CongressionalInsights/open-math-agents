import GroundFans
import TablePull

/-!
# Choosing one sweep cell with enough records and few angular classes
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

def zoneRate (C : ℕ) := 169000*C

lemma zone_budget
    (g : Partition S T v m y) (ta : A ⊆ T)
    (pos : 0 < S.card) (big : S.card^2 ≤ C*A.card)
    (localBound : ∀ b, (A.filter (fun l => zone (g.key l) = b)).card ≤ 169*m^2) :
    ∃ b, m^2 ≤ 10*C*(A.filter fun l => zone (g.key l) = b).card ∧
      ((T.image g.key).filter fun j => zone j = b).card ≤ zoneRate C*m := by
  let J := T.image g.key
  let H := J.image zone
  let f := fun l => zone (g.key l)
  have live : Set.MapsTo f (↑A) (↑H) :=
    fun _ e => mem_image_of_mem _ (mem_image_of_mem _ (ta e))
  have keys : Set.MapsTo zone (↑J) (↑H) := fun _ e => mem_image_of_mem _ e
  by_contra! bad
  have each (b : Box) (_ : b ∈ H) :
      1000*C*(A.filter fun l => f l = b).card ≤
        100*m^2 + (J.filter fun j => zone j = b).card*m := by
    by_cases a : m^2 ≤ 10*C*(A.filter fun l => f l = b).card
    · have cost := Nat.mul_le_mul_right m (bad b a).le
      apply le_trans _ (Nat.le_add_left _ _)
      refine (Nat.mul_le_mul_left _ (localBound b)).trans (le_trans ?_ cost)
      unfold zoneRate
      exact le_of_eq (by ring)
    exact (le_trans (le_of_eq (by ring : 1000*C*(A.filter fun l => f l = b).card =
      100*(10*C*(A.filter fun l => f l = b).card)))
      (Nat.mul_le_mul_left _ (le_of_not_ge a))).trans (Nat.le_add_right ..)
  have all := sum_le_sum each
  rw [←mul_sum,←card_eq_sum_card_fiberwise live,sum_add_distrib,sum_const,smul_eq_mul,
    ←sum_mul,←card_eq_sum_card_fiberwise keys] at all
  have bh : H.card*m^2 ≤ 5*S.card^2 := g.count
  have bj : J.card*m ≤ 74*S.card^2 := g.locations
  have aux := Nat.mul_le_mul_left 1000 big
  rw [show H.card*(100*m^2) = 100*(H.card*m^2) by ring,mul_assoc 1000] at all
  have p := Nat.pow_pos (n := 2) pos
  omega

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.zone_budget
