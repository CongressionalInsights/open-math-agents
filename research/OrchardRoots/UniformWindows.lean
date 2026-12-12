import UniformCost

/-!
# Vanishing conflict density with a uniform threshold for every window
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


/-- Both thresholds and the price coefficient are independent of the large window. -/
theorem linear_cost (C : ℕ) (cp : 0 < C) :
    ∃ b M D : ℕ, 0 < b ∧ ∀ g ≥ b,
      ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
        {v : Line → ℝ} {E : ℝ² → Finset ℝ²}, M ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
        (∀ a ∈ S, E a ⊆ S) →
        C*collisions S E T T v y g ≤ 7*(S.card^2*g) + (budget E S+S.card)*D*g := by
  let f := width C
  let H := ample C f
  have hp : 0 < H := by unfold H ample; positivity
  obtain ⟨b,R,r,bp,F,ok⟩ := pencil C H cp hp
  let m := f*b
  let D := ticketRate F R C m
  refine ⟨b,m,C*D,bp,?_⟩
  intro g bg S T x y z h v E ms cap u tr o es
  have gp := bp.trans_le bg
  have mp : 0 < m := mul_pos (positive cp).2 bp
  obtain ⟨I,at'⟩ := atlas cap u es (C*m+4) (C*(m+g)+4)
  let W := tickets F R I S
  let U := T.filter (Light S T h v y C (m+g))
  have ut : U ⊆ T := filter_subset ..
  have miss : C*(T \ U).card ≤ S.card^2 := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      (Zone.too_many u o tr Subset.rfl (Nat.add_pos_left mp g) C)
    intro l e
    obtain ⟨i,n⟩ := mem_sdiff.mp e
    exact mem_filter.mpr ⟨i,lt_of_not_ge fun le => n (mem_filter.mpr ⟨i,le⟩)⟩
  let A := T.filter (crowded S E T U v y g C W)
  have st : A ⊆ T := filter_subset ..
  have cut : C*A.card ≤ 2*S.card^2 := by
    let Z := A.filter fun l => ¬ Robust S T A v y m b H R F l
    let Z' := A.filter fun l => C*m < (allInputs S T h v m y l).card
    have sub : A ⊆ Z ∪ Z' := by
      intro k i
      by_cases kl : Light S T h v y C m k
      · exact mem_union_left _ (mem_filter.mpr ⟨i,
          isolated cap at' es tr o u ut (fun _ e => (mem_filter.mp e).2)
            st (st i) kl (fun _ i => (mem_filter.mp i).2) cp bp bg rfl⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨i,lt_of_not_ge kl⟩)
    refine (Nat.mul_le_mul_left C ((card_le_card sub).trans (card_union_le ..))).trans ?_
    rw [mul_add,two_mul]
    exact Nat.add_le_add (ok le_rfl rfl ms cap tr o st).le (Zone.too_many u o tr st mp C)
  refine (wide_cost tr o ut miss cut).trans (Nat.add_le_add le_rfl ?_)
  exact (Nat.mul_le_mul_left C (ticket_bound at' F R gp)).trans_eq (by unfold D;ring)

/-- Choose J once. All sufficiently large samples and all g ≥ J obey
the conflict bound with the very same sparsity threshold 1/J. -/
theorem uniform_windows (K : ℕ) (kp : 0 < K) :
    ∃ J : ℕ, 0 < J ∧ ∀ g ≥ J,
      ∀ {S : Finset ℝ²} {T : Finset Line} {x y z : Line → ℝ²} {h : ℝ}
        {v : Line → ℝ} {E : ℝ² → Finset ℝ²}, J ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Trio S T y x z → Ordered S T h v →
        (∀ a ∈ S, E a ⊆ S) → J*budget E S ≤ S.card^2 →
        K*collisions S E T T v y g < S.card^2*g := by
  obtain ⟨b,M,D,bp,w⟩ := linear_cost (10*K) (by positivity)
  let J := b+M+D
  have jp : 0 < J := by unfold J; omega
  refine ⟨J,jp,?_⟩
  intro g jg S T x y z h v E js cap u tr o es mass
  have d : D ≤ J := Nat.le_add_left ..
  have extra : (budget E S+S.card)*D ≤ 2*S.card^2 := by
    rw [add_mul,mul_comm (budget E S),two_mul]
    refine Nat.add_le_add ((Nat.mul_le_mul_right _ d).trans mass) ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (d.trans js)
  have bound := (w g ((by unfold J; omega : b ≤ J).trans jg)
    ((by unfold J;omega : M ≤ J).trans js) cap u tr o es).trans
      (Nat.add_le_add le_rfl (Nat.mul_le_mul_right g extra))
  rw [mul_assoc,mul_assoc 2] at bound
  have gp := jp.trans_le jg
  have sp := jp.trans_le js
  have pos : 0 < S.card^2*g := by positivity
  omega

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.linear_cost
#print axioms OrchardRoots.Broad.uniform_windows
