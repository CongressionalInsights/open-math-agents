import SignCell
import FlowSelection

/-!
# How a crossing inside the cell reappears in the original pencil
-/

namespace OrchardRoots.Flow
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}
variable {P G F : Finset (Line × Line)} {w : Line × Line} {J : ℕ}

open Broad (along along_paint)
open Zone (Wires)
open Belt (paint region spot)
variable {b c u₀ : ℝ²}
open Roof (Ray read Sep under Over)
variable {a₀ : Ray} {O R Z : Finset Ray} {N : ℕ}
variable {D b I : ℕ}

def Mix (S : Finset ℝ²) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (D : ℕ) (l k : Line) :=
  ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ k → p ≠ q ∧
    ∃ t, val h t (chart p) = val h t (chart q) ∧
      Belt.dist (code S h v y l) (seen h S p t) ≤ D

def partners (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d D : ℕ) (l : Line) :=
  (view S T h v y d l).filter (Mix S h v y D l)

lemma physical (sub : ∀ l ∈ T, l ∈ four S) : T.card ≤ S.card^2 := by
  let join := fun p : ℝ² × ℝ² => line[ℝ,p.1,p.2]
  have inc : T ⊆ (S ×ˢ S).image join := by
    intro l el
    obtain ⟨⟨p,ep,q,eq,_,z⟩,_⟩ := sub l el
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨ep,eq⟩,z⟩
  exact (card_le_card inc).trans (card_image_le.trans_eq (by rw [card_product,sq]))

structure Patch (S B : Finset ℝ²) (T : Finset Line) (X : Finset ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) : Prop where
  sub : B ⊆ S
  fixed : ∀ l ∈ T, Cell S B X h (v l) (height h v y l)
  keep : ∀ l ∈ T, ∀ p ∈ S, p ∈ l → p ∈ B

lemma patch (o : Ordered S T h v) (mark : Marked S T y) (l : Line) (d : ℕ) :
    Patch S (pool S h v y d l) (view S T h v y d l) (code S h v y l) h v y :=
  ⟨filter_subset ..,fun _ i => inside o mark i,fun _ i => (localized o mark i).2.2⟩

lemma Patch.four (g : Patch S B T X h v y) (sub : ∀ l ∈ T, l ∈ Sweep.four S) :
    ∀ l ∈ T, l ∈ Sweep.four B :=
  fun l i => mem_after_restriction g.sub (sub _ i) (g.keep l i)

lemma Patch.mark (g : Patch S B T X h v y) (mr : Marked S T y) : Marked B T y :=
  fun l i => ⟨g.keep l i _ (mr _ i).1 (mr _ i).2,(mr _ i).2⟩

lemma Patch.order (g : Patch S B T X h v y) (o : Ordered S T h v) : Ordered B T h v :=
  fun _ i _ a b _ c e => o _ i _ (g.sub a) b _ (g.sub c) e

lemma Patch.cross_pair (g : Patch S B T X h v y)
    (le : Belt.dist (code B h v y l) (code B h v y k) ≤ d)
    (hl : l ∈ T) (hk : k ∈ T)
    (each : ∀ p ∈ B, p ∈ l → ∀ q ∈ B, q ∈ k → p ≠ q ∧
      ∃ t, read (ray h p) t = read (ray h q) t ∧
        Cell S B X h t (read (ray h p) t)) :
    k ∈ partners S T h v y d B.card l := by
  have kclose : k ∈ view S T h v y d l :=
    mem_filter.mpr ⟨hk,((g.fixed l hl).short (g.fixed k hk) g.sub).1.le.trans le⟩
  refine mem_filter.mpr ⟨kclose,?_⟩
  intro p i a q j b
  obtain ⟨n,t,tie,c⟩ := each p (g.keep _ hl p i a) a q (g.keep _ hk q j b) b
  exact ⟨n,t,tie,((g.fixed l hl).short c g.sub).2⟩

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.physical
#print axioms OrchardRoots.Flow.patch
#print axioms OrchardRoots.Flow.Patch.cross_pair
