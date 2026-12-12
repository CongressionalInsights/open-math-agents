import ContactStars

/-!
# A wire meets separated terminals in a well-defined order
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Good relative relative_value)
open Belt (dist triangle paint spot)
open Broad (along along_paint seen)
open OrchardRoots.Flow (visible)
open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
variable {V : Finset Cell} {S X Y Z W : Cell} {p q a z : ℝ²}
  {h s t u v w : ℝ} {d k m n r : ℕ} {B : Cell → Set ℝ²}
  {f : Cell → ℝ² → ℝ}

def hits (B : Cell → Set ℝ²) (h : ℝ) (X : Cell) (p : ℝ²) :=
  ∃ s : ℝ, loc h p s ∈ B X

def apart (V : Finset Cell) (d : ℕ) :=
  ∀ X ∈ V, ∀ Y ∈ V, X ≠ Y → 100*d < dist X Y

structure Arrayed (S : Cell) (h : ℝ) (V : Finset Cell) (d : ℕ)
    (B : Cell → Set ℝ²) (f : Cell → ℝ² → ℝ) : Prop where
  spaced : apart V d
  star : ∀ X ∈ V, Star S h d X (B X)
  selected : ∀ X p, hits B h X p → loc h p (f X p) ∈ B X

theorem arrange (sp : apart V d) (has : ∀ X ∈ V, (visible S h X d).Nonempty) :
    ∃ B f, Arrayed S h V d B f := by
  choose! B z using (fun X e => make_star (has X e))
  choose! f ok using (show ∀ X p, hits B h X p → ∃ t, loc h p t ∈ B X from fun _ _ i => i)
  exact ⟨B,f,sp,z,ok⟩

variable {a b : ℝ²}

lemma Arrayed.disjoint (o : Arrayed S h V d B f)
    (i : X ∈ V) (j : Y ∈ V) (ne : X ≠ Y) : Disjoint (B X) (B Y) := by
  apply Set.disjoint_left.mpr
  intro z x y
  have r := (o.star X i).near z x
  have t := (o.star Y j).near z y
  unfold nearby at r t
  have g := triangle X (paint (relative h 1 0) S z) Y
  rw [Belt.flip (paint (relative h 1 0) S z) Y] at g
  have := o.spaced X i Y j ne
  omega

lemma Arrayed.distance (o : Arrayed S h V d B f)
    (i : X ∈ V) (a : loc h p s ∈ B X) : dist X (seen h S p s) ≤ 3*d := by
  have t := (o.star X i).near _ a
  unfold nearby at t
  rwa [loc_paint] at t

lemma Arrayed.inside (o : Arrayed S h V d B f)
    (i : X ∈ V) (j : Y ∈ V) (a : loc h p s ∈ B X) (b : loc h p t ∈ B X)
    (c : loc h p u ∈ B Y) (w : Glass.bounds s u t) : X = Y := by
  by_contra ne
  have low := o.spaced X i Y j ne
  have r := o.distance i a
  have l := o.distance i b
  have e := o.distance j c
  have mid := Glass.sweep_dist S h p w
  have q := triangle (seen h S p s) X (seen h S p t)
  have k := triangle X (seen h S p s) (seen h S p u)
  have t' := triangle X (seen h S p u) Y
  rw [Belt.flip _ X] at q
  rw [Belt.flip (seen h S p u) Y] at t'
  omega

lemma loc_segment (e : s ≤ t) (m : z ∈ segment ℝ (loc h p s) (loc h p t)) :
    ∃ u : ℝ, s ≤ u ∧ u ≤ t ∧ z = loc h p u := by
  obtain ⟨a,b,i,j,k,rfl⟩ := m
  refine ⟨a*s+b*t,?_,?_,?_⟩
  · nlinarith only [mul_nonneg j (sub_nonneg.mpr e),congrArg (fun r : ℝ => r*s) k]
  · nlinarith only [mul_nonneg i (sub_nonneg.mpr e),congrArg (fun r : ℝ => r*t) k]
  ext c
  fin_cases c
  · simp [loc,along,spot]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change a*(relative h 1 0).value p s + b*(relative h 1 0).value p t =
    (relative h 1 0).value p (a*s+b*t)
  unfold Zone.Wires.value
  linear_combination (relative h 1 0).offset p*k

lemma loc_eq (e : loc h p s = loc h q t) :
    s = t ∧ val h s (chart p) = val h s (chart q) := by
  have a : s = t := congrArg (fun z : ℝ² => z 0) e
  subst t
  have w : (relative h 1 0).value p s = (relative h 1 0).value q s :=
    congrArg (fun z : ℝ² => z 1) e
  refine ⟨rfl,?_⟩
  rwa [relative_value,relative_value,one_mul,one_mul,sub_left_inj] at w

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.arrange
#print axioms OrchardRoots.Shore.Arrayed.inside
#print axioms OrchardRoots.Shore.loc_segment
#print axioms OrchardRoots.Shore.loc_eq
