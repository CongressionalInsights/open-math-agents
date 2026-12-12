import PencilSigns

/-!
# One finite catalog at each possible anchor, independent of the pivot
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


def Atlas (S : Finset ℝ²) (h : ℝ) (E : ℝ² → Finset ℝ²)
    (M d : ℕ) (I : ℝ² → Finset (Finset ℝ²)) : Prop :=
  ∀ a ∈ S, (I a).card ≤ 80000*((E a).card+1)*(M+d+1) ∧
    (∀ B ∈ I a, B.card ≤ Belt.listCap M) ∧
    ∀ (p : ℝ²) (τ σ s : ℝ),
      Belt.dist (seen h (E a) p τ) (seen h (E a) p σ) ≤ M →
      Belt.dist (seen h (E a) p τ) ((relative h 1 a).act (E a) s) ≤ d →
      ∃ P ∈ I a, ∃ Q ∈ I a, seen h (E a) p τ ∆ seen h (E a) p σ ⊆ P ∪ Q

lemma atlas (cap : NonCollinearFor 5 (S : Set ℝ²)) (u : Good S h)
    (e : ∀ a ∈ S, E a ⊆ S) (M d : ℕ) :
    ∃ I, Atlas S h E M d I := by
  have loc (a) (ea : a ∈ S) := Belt.segment_catalog
    ((Zone.relative_inj u one_ne_zero a).mono (coe_subset.mpr (e a ea)))
    ((Zone.relative_cap cap one_ne_zero a h).subset (e a ea)) M d
  choose! I f using loc
  refine ⟨I,fun a ea => ⟨(f a ea).1,(f a ea).2.1,?_⟩⟩
  intro p τ σ s short near
  have w := (f a ea).2.2 (x := along h a p τ) (y := along h a p σ) (s := s)
  rw [along_paint,along_paint,
    show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..] at w
  exact w short near

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.atlas
