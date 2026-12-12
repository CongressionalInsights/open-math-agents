import HistoryCost

/-!
# Budget over the complete input order at all four possible pivots
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

variable {pivot : Line → ℝ²}

open MvPolynomial

variable {F : Model r} {w : Fin r → ℚ} {x : ℝ² → Line → ℝ}

variable (u : Universal R m F) (nz : aeval (fun i => (w i : ℝ)) F ≠ 0)
  (o : Ordered S T h v) (sub : ∀ l ∈ T, l ∈ four S) (obs : Reading S T x)
  (g : Partition S T v m pivot) (a : Marked S T pivot)

include u nz o sub obs a g in
theorem failure_budget {D : Finset Line} (ss : D ⊆ T)
    (bad : ∀ l ∈ D, x (pivot l) l ∉ forecasts T v m x F w (pivot l) l) :
    R*m*D.card ≤ (R*r*74+70*m)*S.card^2 := by
  let K := T.image g.key
  let B := K.image zone
  let f : Line → Box := zone ∘ g.key
  have maps : Set.MapsTo f (↑D) (↑B) :=
    fun l a => mem_image_of_mem _ (mem_image_of_mem _ (ss a))
  have all : Set.MapsTo zone (↑K) (↑B) := fun _ h => mem_image_of_mem _ h
  have one (b) (_ : b ∈ B) : R*(D.filter fun l => f l = b).card ≤
      R*r*(K.filter fun j => zone j = b).card + 14*m^2 :=
    failures_in_cell u nz o sub obs g a b ((filter_subset ..).trans ss)
      (fun _ h => (mem_filter.mp h).2) (fun _ h => bad _ (mem_filter.mp h).1)
  have h := sum_le_sum one
  rw [←mul_sum,←card_eq_sum_card_fiberwise maps,sum_add_distrib,←mul_sum,
    ←card_eq_sum_card_fiberwise all,sum_const,smul_eq_mul] at h
  have first : K.card*m ≤ 74*S.card^2 := g.locations
  have last : B.card*m^2 ≤ 5*S.card^2 := g.count
  calc
    _ = R*D.card*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m h
    _ = R*r*(K.card*m) + 14*m*(B.card*m^2) := by ring
    _ ≤ R*r*(74*S.card^2) + 14*m*(5*S.card^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ first) (Nat.mul_le_mul_left _ last)
    _ = _ := by ring

include u nz o sub obs in
theorem count_missed (cap : NonCollinearFor 5 (S : Set ℝ²)) (mp : 0 < m) (ms : m ≤ S.card) :
    R*m*(missed S T v m x F w).card ≤ (R*r*74+70*m)*S.card^2 := by
  let D := missed S T v m x F w
  have pick (L) (l : L ∈ T) : ∃ p ∈ S, p ∈ L ∧
      (L ∈ D → x p L ∉ forecasts T v m x F w p L) := by
    by_cases e : L ∈ D
    · obtain ⟨p,hp,c,z⟩ := (mem_filter.mp e).2
      exact ⟨p,hp,c,fun _ => z⟩
    have z := card_pos.mp (show 0 < (S.filter fun p => p ∈ L).card by
      rw [four_points (sub L l)];decide)
    obtain ⟨p,hp⟩ := z
    exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,fun w => (e w).elim⟩
  choose! pivot state using pick
  have mark : Marked S T pivot := fun l h => ⟨(state l h).1,(state l h).2.1⟩
  obtain ⟨p⟩ := partition cap o sub mark mp ms
  exact failure_budget u nz o sub obs p mark (filter_subset ..)
    (fun l h => (state l (mem_filter.mp h).1).2.2 h)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.count_missed
