import BothCosts
import HiddenTargets

/-!
# Vanishing conflict density across all pivots and all nonpivot roles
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


/-- In any arbitrary choice of one pivot per four-point line, count all ordered
pairs of lines with the same pivot and rank increment in [1,g). A conflict
means *some* nonpivot point on the later line and *some* nonpivot point on the
earlier line form a pair in E. No matching of the lines is selected. -/
theorem all_windows (K : ℕ) (kp : 0 < K) :
    ∃ t : ℕ, 0 < t ∧ ∀ g ≥ t, ∃ J : ℕ, g ≤ J ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
        {v : Line → ℝ} {E : ℝ² → Finset ℝ²}, J ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
        (∀ a ∈ S, E a ⊆ S) → J*budget E S ≤ S.card^2 →
        K*collisions S E T T v y g < S.card^2*g := by
  let C := 14*K
  let f := width C
  let H := ample C f
  have cp : 0 < C := by unfold C; positivity
  have hp : 0 < H := by unfold H ample; positivity
  obtain ⟨t,R,r,tp,F,ok⟩ := pencil C H cp hp
  refine ⟨t,tp,?_⟩
  intro g tg
  have gp := tp.trans_le tg
  let m := f*g
  let p := C*price F R (C*g)
  let J := g + m + p
  refine ⟨J,by unfold J;omega,?_⟩
  intro S T x y z h v E size cap u tr o e mass
  have ms : m ≤ S.card := (show m ≤ J by unfold J;omega).trans size
  have pj : p ≤ J := Nat.le_add_left ..
  obtain ⟨U,ut,miss,hd⟩ := hidden_core F R cap u tr o e gp (pj.trans size)
    ((Nat.mul_le_mul_right _ pj).trans mass)
  let A := T.filter (loaded S E T U v y g C)
  have at' : A ⊆ T := filter_subset ..
  have cut : C*A.card < S.card^2 := by
    have a := ok tg rfl ms cap tr o at'
    refine lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card ?_)) a
    exact fun k ek => mem_filter.mpr ⟨ek,unloaded tr o u ut hd at' (at' ek)
      (fun _ i => (mem_filter.mp i).2) cp gp rfl⟩
  have l := full_cost tr o ut miss cut.le
  have sp : 0 < S.card := (gp.trans_le (show g ≤ J by unfold J;omega)).trans_le size
  have pos : 0 < S.card^2*g := by positivity
  unfold C at l
  rw [mul_assoc] at l
  omega

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.all_windows
