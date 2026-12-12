import ArmPairs

/-!
# A uniform set of exceptional targets common to every earlier subfamily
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


theorem hidden_core (F : Tests (Fin r)) (R : ℕ) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (u : Good S h) (tr : Trio S T y x z) (o : Ordered S T h v)
    (e : ∀ a ∈ S, E a ⊆ S) (gp : 0 < g)
    (sz : C*price F R (C*g) ≤ S.card) (mass : C*price F R (C*g)*budget E S ≤ S.card^2) :
    ∃ U ⊆ T, C*(T \ U).card ≤ 5*S.card^2 ∧ ∀ l ∈ U, Hidden S E T h v y g F R l := by
  let M := C*g
  let L := fun l => M < (allInputs S T h v g y l).card
  let V := T.filter fun l => ¬ L l
  let Y := fun ρ : ℝ => V.filter (Visible S E T h ρ v g y F R)
  let U := T.filter (Hidden S E T h v y g F R)
  refine ⟨U,filter_subset ..,?_,fun _ j => (mem_filter.mp j).2⟩
  have vt : V ⊆ T := filter_subset ..
  have vl (l) (i : l ∈ V) : (allInputs S T h v g y l).card ≤ M :=
    le_of_not_gt (mem_filter.mp i).2
  have cost (ρ : ℝ) (n : ρ ≠ 0) : C*(Y ρ).card ≤ 2*S.card^2 :=
    Zone.small_pool sz mass (visible_count F R cap u tr o gp n vt e vl)
  have sub : T \ U ⊆ T.filter L ∪ Y 1 ∪ Y (-1) := by
    intro l el
    obtain ⟨j,d⟩ := mem_sdiff.mp el
    by_cases ex : L l
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨j,ex⟩))
    have k : l ∈ V := mem_filter.mpr ⟨j,ex⟩
    by_cases a : Visible S E T h 1 v g y F R l
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨k,a⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨k,Classical.byContradiction fun b =>
      d (mem_filter.mpr ⟨j,a,b⟩)⟩)
  have j₀ : C*(T.filter L).card ≤ S.card^2 := Zone.too_many u o tr Subset.rfl gp C
  have j₁ := cost 1 one_ne_zero
  have j₂ := cost (-1) (neg_ne_zero.mpr one_ne_zero)
  have le := Nat.mul_le_mul_left C ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) le_rfl)))
  rw [mul_add,mul_add] at le
  omega

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.hidden_core
