import WideWindow

/-!
# An estimate linear in the width, including the cost of the catalog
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

open History (Partition Ordered Trio Marked zone position position_inj)
open Window (inZone sample size_sample zoneRate)
open Gap (Earlier index)
variable {X G : Finset ℝ²} {A₀ V₀ : Finset Line}
   {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ} {g K : ℕ}
   {P : Partition S T v m y} {c : Box}

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}

lemma wide_cost {W : Finset (Line × Line)} (tr : Trio S T y x z) (o : Ordered S T h v)
    (ut : U ⊆ T) (miss : C*(T \ U).card ≤ S.card^2)
    (small : C*(T.filter (crowded S E T U v y g C W)).card ≤ 2*S.card^2) :
    C*collisions S E T T v y g ≤ 7*(S.card^2*g) + C*W.card := by
  let G := Unpaid S E T v y g W
  let M := T.filter (crowded S E T U v y g C W)
  have reverse : collisions S E T U v y g ≤ (∑ j ∈ T, (U.filter fun l => G l j).card) + W.card := by
    have rev : ∑ l ∈ U, (T.filter (G l)).card = ∑ j ∈ T, (U.filter fun l => G l j).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G
    rw [←rev]
    refine le_trans ?_ (Nat.add_le_add le_rfl (ticket_slices W T U))
    rw [←sum_add_distrib]
    refine sum_le_sum fun l _ => (card_le_card ?_).trans (card_union_le ..)
    intro j e
    obtain ⟨i,w⟩ := mem_filter.mp e
    by_cases d : (l,j) ∈ W
    · exact mem_union_right _ (mem_filter.mpr ⟨i,d⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨i,w,d⟩)
  have split : collisions S E T T v y g =
      collisions S E T (T \ U) v y g + collisions S E T U v y g :=
    (sum_sdiff ut).symm
  have left : C*collisions S E T (T \ U) v y g ≤ 2*(S.card^2*g) :=
    (Nat.mul_le_mul_left _ (any_cost tr o)).trans
      (by rw [←mul_assoc];exact (Nat.mul_le_mul_right _ miss).trans_eq (by ring))
  have right : C*collisions S E T U v y g ≤ 5*(S.card^2*g) + C*W.card := by
    have st : M ⊆ T := filter_subset ..
    refine (Nat.mul_le_mul_left C reverse).trans ?_
    rw [mul_add]
    apply Nat.add_le_add_right
    rw [←sum_sdiff st,mul_add]
    have low : C*∑ j ∈ T \ M, (U.filter fun l => G l j).card ≤ S.card^2*g := by
      rw [mul_sum]
      refine le_trans (b := ∑ _ ∈ T \ M, g) (sum_le_sum ?_) ?_
      · intro j ej
        obtain ⟨j',a⟩ := mem_sdiff.mp ej
        exact le_of_not_ge fun w => a (mem_filter.mpr ⟨j',w⟩)
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (Grouping.all_lines tr))
    have high : C*∑ j ∈ M, (U.filter fun l => G l j).card ≤ 2*S.card^2*(2*g) := by
      refine le_trans (Nat.mul_le_mul_left C (show _ ≤ M.card*(2*g) from ?_)) ?_
      · rw [←smul_eq_mul,←sum_const]
        refine sum_le_sum fun j _ => (card_le_card ?_).trans
          (nearby (unique tr o Subset.rfl) ut g j)
        intro l e
        obtain ⟨i,w⟩ := mem_filter.mp e
        exact mem_filter.mpr ⟨i,Conflict.close w.1 |>.flip⟩
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ small
    exact (Nat.add_le_add low high).trans_eq (by ring)
  rw [split,mul_add]
  omega

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.wide_cost
