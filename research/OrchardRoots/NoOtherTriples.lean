import TriangleEdges

/-!
# All collinear triples of the sixteen marks belong to the six prescribed lines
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

lemma line_back (a : chart z ∈ line[ℝ,chart p,chart q]) : z ∈ line[ℝ,p,q] := by
  obtain ⟨s,h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp a
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨s,chart.injective ?_⟩
  simpa only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,map_add,map_smul,map_sub] using h

lemma Triple.side (a : Triple S G f u l p q z) (b : Carries S G f u p i j) :
    Menelaus.Side (chart (read f u i)) (chart (read f u j)) (chart p) := by
  obtain ⟨_,_,_,_,_,t⟩ := a.good
  obtain ⟨k,m,o,e⟩ := b.onEdge
  refine ⟨chart.injective.ne (a.extra _).symm,chart.injective.ne (a.extra _).symm,line_chart ?_⟩
  rw [line_through (a.roles.physical _ m) (o.line a.roles m).2 (o.rev.line a.roles m).2
    ((t.injective a.roles).ne b.ne)]
  exact e

lemma Triple.contradiction (a : Triple S G f u l p q z)
    (x : Carries S G f u p i j) (k : Carries S G f u q i b) (m : Carries S G f u z j b)
    (sel : Selected S G f h v y d r w R P (extend3 S) u) : False := by
  obtain ⟨c,e⟩ := fourth i j b x.ne k.ne m.ne
  have g := sel.1.1
  have v : (chart (read f u i)) ∉ line[ℝ,chart (read f u j),chart (read f u b)] := by
    intro t
    obtain ⟨s,es,o,_⟩ := m.onEdge
    have y := line_back t
    rw [line_through (a.roles.physical _ es) (o.line a.roles es).2 (o.rev.line a.roles es).2
      ((g.injective a.roles).ne m.ne)] at y
    exact (g.only a.roles es m.ne o y).elim x.ne k.ne
  have cut : Menelaus.Cut (chart (read f u i)) (chart (read f u j)) (chart (read f u b))
      (chart p) (chart q) (chart z) :=
    ⟨chart.injective.ne ((g.injective a.roles).ne m.ne),v,a.side x,a.cycle.side k,
      a.cycle.cycle.side m,line_chart (by rw [a.straight _ a.one.2 _ a.two.2 a.pq];exact a.three.2)⟩
  have inc (i : Fin 4) : chart (read f u i) ∈ (marks S G f u).image chart :=
    mem_image_of_mem _ (g.includes a.roles (mem_image_of_mem _ (mem_univ i)))
  exact sel.2 ⟨_,e,Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨inc j,inc b⟩,
    _,mem_image_of_mem _ a.one.1,_,mem_image_of_mem _ a.two.1,_,mem_image_of_mem _ a.three.1,cut⟩)⟩

def Exact (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²) (u : Line × Line) :=
  ∀ p ∈ marks S G f u, ∀ q ∈ marks S G f u, ∀ z ∈ marks S G f u,
    p ≠ q → q ≠ z → z ≠ p → z ∈ line[ℝ,p,q] → line[ℝ,p,q] ∈ edges G f u

theorem Selected.exact (sel : Selected S G f h v y d r w R P (extend3 S) u)
    (g : Roles S G f) : Exact S G f u := by
  intro p ep q eq z ez n m t e
  by_contra no
  have a : Triple S G f u line[ℝ,p,q] p q z :=
    ⟨⟨straight_of_pair p q,no,g,sel.free,h,v,y,r,P,sel.1.1⟩,
    ⟨ep,left_mem_affineSpan_pair ..⟩,⟨eq,right_mem_affineSpan_pair ..⟩,⟨ez,e⟩,n,m,t⟩
  obtain ⟨_,_,_,_,_,_,b,x|x⟩ := a.triangle
  · exact a.contradiction b x.1 x.2 sel
  exact a.flip.contradiction b x.1 x.2 sel

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Triple.side
#print axioms OrchardRoots.Frame.Triple.contradiction
#print axioms OrchardRoots.Frame.Selected.exact
