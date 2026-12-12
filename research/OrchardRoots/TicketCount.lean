import BeltCatalog

/-!
# Pairs whose pivot is recovered from a single member of the catalog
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


def atPoint (F : Tests (Fin r)) (R : ℕ) (a : ℝ²) (P : Finset ℝ²) : Finset (Line × Line) :=
  ((run F R P) ×ˢ P).image fun w => (line[ℝ,a,w.1],line[ℝ,w.2,w.1])

def tickets (F : Tests (Fin r)) (R : ℕ) (I : ℝ² → Finset (Finset ℝ²))
    (S : Finset ℝ²) := S.biUnion fun a => (I a).biUnion (atPoint F R a)

def rate (F : Tests (Fin r)) (R M : ℕ) :=
  80000*((cost F)^[R] (Belt.listCap M)*Belt.listCap M)

lemma ticket_count (at' : Atlas S h E M d I) (F : Tests (Fin r)) (R : ℕ) :
    (tickets F R I S).card ≤ (budget E S+S.card)*(rate F R M*(M+d+1)) := by
  have one (a) (ea : a ∈ S) :
      ((I a).biUnion (atPoint F R a)).card ≤ ((E a).card+1)*(rate F R M*(M+d+1)) := by
    let t := (cost F)^[R] (Belt.listCap M)*Belt.listCap M
    have small (P) (ep : P ∈ I a) : (atPoint F R a P).card ≤ t := by
      have s := (at' _ ea).2.1 P ep
      refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul (run_cost F R s) s
    exact (card_biUnion_le_card_mul _ _ _ small).trans
      ((Nat.mul_le_mul_right _ (at' _ ea).1).trans_eq (by unfold rate t; ring))
  refine card_biUnion_le.trans ((sum_le_sum one).trans ?_)
  rw [←sum_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact le_rfl

lemma ticket_slices (W : Finset (Line × Line)) (T U : Finset Line) :
    ∑ l ∈ U, (T.filter fun j => (l,j) ∈ W).card ≤ W.card := by
  let A := W.filter fun w => w.1 ∈ U
  have maps : Set.MapsTo (fun w : Line × Line => w.1) (A : Set (Line × Line)) (U : Set Line) := by
    intro w e
    change w ∈ A at e
    exact (mem_filter.mp e).2
  refine le_trans ?_ (card_le_card (show A ⊆ W from filter_subset ..))
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_le_sum fun l el => ?_
  apply card_le_card_of_injOn (fun j => (l,j))
  · exact fun j e => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp e).2,el⟩,rfl⟩
  exact fun _ _ _ _ eq => congrArg Prod.snd eq

def ticketRate (F : Tests (Fin r)) (R C m : ℕ) :=
  rate F R (C*m+4)*(2*C*m+C+9)

lemma ticket_bound (at' : Atlas S h E (C*m+4) (C*(m+g)+4) I)
    (F : Tests (Fin r)) (R : ℕ) (gp : 0 < g) :
    (tickets F R I S).card ≤ (budget E S+S.card)*ticketRate F R C m*g := by
  refine (ticket_count at' F R).trans ?_
  unfold ticketRate
  rw [mul_assoc,mul_assoc (rate ..)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  nlinarith [Nat.mul_le_mul_left (2*C*m+9) gp]

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.ticket_count
#print axioms OrchardRoots.Broad.ticket_slices
#print axioms OrchardRoots.Broad.ticket_bound
