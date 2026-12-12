import NinetyJoins

/-!
# A common 16-point diagram, retaining the original center and partner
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
variable {Ξ : ℝ² → ℝ² → ℝ² → Finset ℝ²}

lemma Selected.smaller (x : Selected S G f h v y d r w R P Λ u)
    (sub : ∀ p q z, Ξ p q z ⊆ Λ p q z) : Selected S G f h v y d r w R P Ξ u := by
  refine ⟨x.1,?_⟩
  rintro ⟨o,b,k|k⟩
  · exact x.2 ⟨o,b,Or.inl (sub _ _ _ k)⟩
  exact x.2 ⟨o,b,Or.inr k⟩

structure Diagram (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (d r w R : ℕ)
    (P : Finset (ℝ² × ℝ²)) (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) (u : Line × Line) : Prop where
  selected : Selected S G f h v y d r w R P Λ u
  free : Free S (read f u)
  left : u.1 ∈ edges G f u
  right : u.2 ∈ edges G f u
  six : (edges G f u).card = 6
  sixteen : (marks S G f u).card = 16
  exact : Exact S G f u
  ordinary : (spanLines (marks S G f u) \ edges G f u).card = 84
  ninety : (spanLines (marks S G f u)).card = 90

def both (S : Finset ℝ²) (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) :=
  fun p q z => Λ p q z ∪ extend3 S p q z

lemma diagram (x : Selected S G f h v y d r w R P (both S Λ) u)
    (g : Roles S G f) : Diagram S G f h v y d r w R P Λ u := by
  have a : Selected S G f h v y d r w R P (extend3 S) u :=
    x.smaller (fun _ _ _ => subset_union_right)
  have p := a.1.1
  obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp p.1).1
  exact ⟨x.smaller (fun _ _ _ => subset_union_left),a.free,
    mem_filter.mpr ⟨l,0,1,by decide,left_on _ _⟩,
    mem_filter.mpr ⟨r,2,3,by decide,right_on _ _⟩,
    p.six g,p.sixteen g,a.exact g,a.ordinary g,a.ninety g⟩

def DiagramCenter (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d H L J M : ℕ) (D : Tests (Fin (length M))) (r w R : ℕ)
    (P : Finset (ℝ² × ℝ²)) (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) (l : Line) :=
  ∃ G W, Locale S T G W h v y d H ∧ Reading W J M D ∧ l ∈ G ∧
    d^2 ≤ L*(G.filter fun k => Diagram S G f h v y d r w R P Λ (l,k)).card

lemma diagram_center (g : Roles S T f) (a : Choice S T f h v y d H L J M D r w R P (both S Λ) l) :
    DiagramCenter S T f h v y d H L J M D r w R P Λ l := by
  obtain ⟨G,W,z,reading,m,b⟩ := a
  exact ⟨G,W,z,reading,m,b.trans (Nat.mul_le_mul_left _ (card_le_card fun _ i =>
    mem_filter.mpr ⟨(mem_filter.mp i).1,diagram (mem_filter.mp i).2 (g.restrict z.1)⟩))⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Selected.smaller
#print axioms OrchardRoots.Frame.diagram
#print axioms OrchardRoots.Frame.diagram_center
