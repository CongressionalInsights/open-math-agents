import PairNet
import WatchPairs
import FacingTests

/-!
# Two observations of the same pair, and a separating sample mark
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

/-- X can be any subset of S, and the observation parameters are independent. -/
structure Observation (S : Finset ℝ²) (h : ℝ) (d H R : ℕ) (p q : ℝ²) (X : Finset ℝ²)
    (s t : ℝ) : Prop where
  left : p ∈ S
  right : q ∈ S
  ne : p ≠ q
  sub : X ⊆ S
  small : compact S h d H X
  nearLeft : dist X (seen h S p s) ≤ d
  nearRight : dist X (seen h S q t) ≤ d
  low : R ≤ 8*dist X (join S h p q)
  high : dist X (join S h p q) ≤ R

def bars (h : ℝ) (p q : ℝ²) (s t : ℝ) (a : ℝ²) :=
  faces (relative h 1 a) p q s t ((relative h 1 a).value p (time h p q))

lemma bars.swap (g : Good S h) (ep : p ∈ S) (eq : q ∈ S) (ne : p ≠ q)
    (c : bars h p q s t a) : bars h q p t s a := by
  have r : time h p q = time h q p :=
    Zone.unique_time g ep eq ne (tie g ep eq ne) (tie g eq ep ne.symm).symm
  have m : (relative h 1 a).value p (time h p q) =
      (relative h 1 a).value q (time h q p) := by
    rw [relative_value,relative_value,tie g ep eq ne,r]
  unfold bars
  rw [←m]
  exact ⟨c.2,c.1⟩

lemma Observation.swap (g : Good S h) (e : Observation S h d H R p q X s t) :
    Observation S h d H R q p X t s := by
  have b := Spacing.reverse g e.left e.right e.ne
  exact ⟨e.right,e.left,e.ne.symm,e.sub,e.small,e.nearRight,e.nearLeft,
    b ▸ e.low,b ▸ e.high⟩

lemma bars.other (c : bars h p q s t a) : p ≠ a := by
  intro e
  subst p
  have k := c.1
  simp [splitAt,relative_value] at k

lemma foot_close (g : Good S h) (e : Observation S h d H R p q X s t) (ea : a ∈ S)
    (c : bars h p q s t a) (le : d ≤ R) : dist X (join S h a p) ≤ 3*R := by
  have w := foot_time g e.left ea c.other c.1
  have z := sweep_dist S h p w.flip
  change dist (seen h S p s) (join S h p a) ≤ dist (seen h S p s) (join S h p q) at z
  have k := z.trans ((triangle _ X _).trans
    (Nat.add_le_add ((Belt.flip ..).le.trans e.nearLeft) e.high))
  rw [Spacing.reverse g ea e.left c.other.symm]
  exact (triangle _ _ _).trans ((Nat.add_le_add e.nearLeft k).trans (by omega))

lemma foot_narrow (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (ea : a ∈ S) (sub : A ⊆ S) (avoid : a ∉ A) : Roof.Narrow A (fun p => time h p a) := by
  intro s
  apply le_trans _ (Flow.ray_cap cap h s (val h s (chart a)))
  apply card_le_card
  intro p i
  obtain ⟨j,e⟩ := mem_filter.mp i
  have n : p ≠ a := by rintro rfl;exact avoid j
  exact mem_filter.mpr ⟨sub j,e ▸ tie g (sub j) ea n⟩

lemma rate_narrow (g : Good S h) (a : ℝ²) (sub : A ⊆ S) : Roof.Narrow A (rate h a) := by
  intro s
  apply le_trans _ (by decide : 1 ≤ 4)
  apply card_le_one.mpr
  intro p i q j
  obtain ⟨ep,k⟩ := mem_filter.mp i
  obtain ⟨eq,r⟩ := mem_filter.mp j
  exact rate_inj g a (sub ep) (sub eq) (k.trans r.symm)

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.bars.swap
#print axioms OrchardRoots.Glass.Observation.swap
#print axioms OrchardRoots.Glass.bars.other
#print axioms OrchardRoots.Glass.foot_close
#print axioms OrchardRoots.Glass.foot_narrow
#print axioms OrchardRoots.Glass.rate_narrow
