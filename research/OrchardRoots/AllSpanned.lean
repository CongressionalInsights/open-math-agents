import NoOtherTriples

/-!
# Counting lines spanned by an arbitrary finite set of marked points
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good)
open History (Ordered Marked)
open OrchardRoots.Flow (code view partners)
open Belt (dist triangle)
open Track (supports)
open Shift (Tests)
open Recover (length)
open scoped EuclideanGeometry symmDiff

variable {S A B W : Finset ℝ²} {T U V G I : Finset Line} {l k j : Line}
    {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
    {E F : Finset (Line × Line)} {H K L J M C d r N m n : ℕ}
    {D : Tests (Fin (length M))}
open History (position Trio)
open Broad (Conflict collisions)
open Gap (Earlier index)
open Glass (rows)
open OrchardRoots.Flow (neighbors affected)
open Spacing (Distinct Spread)
variable {a p q : ℝ²} {i j b : Fin 4} {P Z : Finset (ℝ² × ℝ²)} {L₀ : ℕ}
variable {u e : Line × Line} {t s : Line} {o : Order4} {c b' : Fin 4} {Q R : ℕ}
open Shore (failing confined)
open Spacing (join)
open OrchardRoots.Flow (visible)
variable {w : ℕ}
open OrchardRoots.Flow (pool scaleCost)
variable {Y : Ban} {B₀ U₀ : Finset Line} {c₀ : Line} {x : Quad}
open Menelaus (badPairs)
variable {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²} {α₀ β₀ γ₀ : ℝ²}
variable {i' j' k' j₁ i₁ k₁ i₂ j₂ : Fin 4} {p' q' z : ℝ²} {β : ℕ}

def spanLines (A : Finset ℝ²) := shadow A.offDiag

lemma span_pair (e : l ∈ spanLines A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ line[ℝ,p,q] = l := by
  obtain ⟨⟨p,q⟩,s,rfl⟩ := mem_image.mp e
  exact ⟨p,(mem_offDiag.mp s).1,q,(mem_offDiag.mp s).2.1,(mem_offDiag.mp s).2.2,rfl⟩

lemma line_cost (A : Finset ℝ²) (e : l ∈ spanLines A) :
    A.offDiag.filter (fun r => line[ℝ,r.1,r.2] = l) = (hitsOf A l).offDiag := by
  obtain ⟨p,_,q,_,_,rfl⟩ := span_pair e
  ext ⟨x,z⟩
  constructor
  · intro i
    obtain ⟨m,h⟩ := mem_filter.mp i
    obtain ⟨ex,ez,n⟩ := mem_offDiag.mp m
    exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨ex,h.le (left_mem_affineSpan_pair ..)⟩,
      mem_filter.mpr ⟨ez,h.le (right_mem_affineSpan_pair ..)⟩,n⟩
  intro i
  obtain ⟨ex,ez,n⟩ := mem_offDiag.mp i
  obtain ⟨xA,xp⟩ := mem_filter.mp ex
  obtain ⟨zA,zp⟩ := mem_filter.mp ez
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨xA,zA,n⟩,straight_of_pair p q _ xp _ zp n⟩

theorem span_total (A : Finset ℝ²) :
    ∑ l ∈ spanLines A, (hitsOf A l).offDiag.card = A.card*A.card-A.card := by
  let f := fun r : ℝ² × ℝ² => line[ℝ,r.1,r.2]
  have x : Set.MapsTo f ↑A.offDiag ↑(spanLines A) := fun _ i => mem_image_of_mem _ i
  rw [←offDiag_card,card_eq_sum_card_fiberwise x]
  exact sum_congr rfl (fun _ i => congrArg card (line_cost A i).symm)

lemma edges_span (g : Roles S G f) : edges G f u ⊆ spanLines (marks S G f u) := by
  intro t i
  obtain ⟨m,_,_,_,_⟩ := mem_filter.mp i
  have e (j) : f t j ∈ marks S G f u :=
    mem_filter.mpr ⟨(g.mark _ m _).1,t,i,(g.mark _ m _).2⟩
  have n := (g.different _ m).ne (show (0 : Fin 4) ≠ 1 by decide)
  exact mem_image.mpr ⟨(f t 0,f t 1),mem_offDiag.mpr ⟨e _,e _,n⟩,
    line_through (g.physical _ m) (g.mark _ m _).2 (g.mark _ m _).2 n⟩

lemma four_on (g : Roles S G f) (e : t ∈ edges G f u) :
    (hitsOf (marks S G f u) t).card = 4 := by
  have y : hitsOf (marks S G f u) t = hitsOf S t := by
    ext p
    simp only [hitsOf,mem_filter]
    exact ⟨fun w => ⟨(mem_filter.mp w.1).1,w.2⟩,
      fun w => ⟨mem_filter.mpr ⟨w.1,t,e,w.2⟩,w.2⟩⟩
  rw [y]
  exact four_points (g.physical _ (mem_filter.mp e).1)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.span_total
#print axioms OrchardRoots.Frame.edges_span
#print axioms OrchardRoots.Frame.four_on
