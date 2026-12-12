import UniformView
import WeightedSites

/-!
# Connected terminals containing every chosen contact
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
abbrev Cell := Finset ℝ²
variable {V : Finset Cell} {S X Y Z W : Cell} {p q a z : ℝ²}
  {h s t u v w : ℝ} {d k m n r : ℕ} {B : Cell → Set ℝ²}
  {f : Cell → ℝ² → ℝ}

def loc (h : ℝ) (p : ℝ²) (s : ℝ) := along h 0 p s

lemma loc_paint (S : Cell) (h : ℝ) (p : ℝ²) (s : ℝ) :
    paint (relative h 1 0) S (loc h p s) = seen h S p s := along_paint ..

def nearby (S : Cell) (h : ℝ) (X : Cell) (d : ℕ) (z : ℝ²) :=
  dist X (paint (relative h 1 0) S z) ≤ d

lemma nearby.segment {a b : ℝ²} (i : nearby S h X d a) (j : nearby S h X d b)
    (k : z ∈ segment ℝ a b) : nearby S h X (3*d) z := by
  let L := paint (relative h 1 0) S
  have x : dist (L z) (L a) ≤ dist (L a) (L b) := card_le_card (Belt.between k)
  have y := triangle (L a) X (L b)
  have u := triangle X (L a) (L z)
  rw [Belt.flip (L a) X] at y
  rw [Belt.flip (L a) (L z)] at u
  change dist X (L a) ≤ d at i
  change dist X (L b) ≤ d at j
  change dist X (L z) ≤ 3*d
  omega

structure Star (S : Cell) (h : ℝ) (d : ℕ) (X : Cell) (L : Set ℝ²) : Prop where
  inhabited : L.Nonempty
  closed : IsCompact L
  one : IsPreconnected L
  near : ∀ z ∈ L, nearby S h X (3*d) z
  covers : ∀ p ∈ visible S h X d, ∃ s, loc h p s ∈ L

theorem make_star (has : (visible S h X d).Nonempty) :
    ∃ L : Set ℝ², Star S h d X L := by
  let A := visible S h X d
  have contact (p : A) : ∃ t : ℝ, nearby S h X d (loc h p.val t) := by
    obtain ⟨t,g⟩ := (mem_filter.mp p.property).2
    exact ⟨t,by unfold nearby; rw [loc_paint];exact g⟩
  choose c a using contact
  let tip := fun p : A => loc h p.val (c p)
  let start : A := ⟨has.choose,has.choose_spec⟩
  let I := fun p => segment ℝ (tip start) (tip p)
  refine ⟨⋃ p : A, I p, ⟨tip start,Set.mem_iUnion.mpr ⟨start,left_mem_segment ..⟩⟩,
    isCompact_iUnion (fun _ => Reach.compact_segment ..),?_,?_,?_⟩
  · exact isPreconnected_iUnion ⟨tip start,Set.mem_iInter.mpr (fun _ => left_mem_segment ..)⟩
      (fun _ => (convex_segment ..).isPreconnected)
  · intro z ez
    obtain ⟨p,i⟩ := Set.mem_iUnion.mp ez
    exact (a start).segment (a p) i
  intro p i
  exact ⟨c ⟨p,i⟩,Set.mem_iUnion.mpr ⟨⟨p,i⟩,right_mem_segment ..⟩⟩

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.nearby.segment
#print axioms OrchardRoots.Shore.make_star
