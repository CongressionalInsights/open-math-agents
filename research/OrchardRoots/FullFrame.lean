import AllJoins
import ManyClean

/-!
# Putting both independent widths and all pair exclusions on the same frames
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

def Full (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (d r w R : ℕ)
    (P : Finset (ℝ² × ℝ²)) (u : Line × Line) :=
  Tested S G f h v y r P u ∧ Controls S G f h v y d w R u ∧
    ∀ p ∈ marks S G f u, ∀ q ∈ marks S G f u, p ≠ q → (p,q) ∉ P

def Wealth (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²)
    (d H L J M : ℕ) (D : Tests (Fin (length M))) (r w R : ℕ)
    (P : Finset (ℝ² × ℝ²)) (l : Line) :=
  ∃ G W, Locale S T G W h v y d H ∧ Reading W J M D ∧ l ∈ G ∧
    d^2 ≤ L*(G.filter fun k => Full S G f h v y d r w R P (l,k)).card

lemma Tested.less (a : Tested S G f h v y r Z u) (s : P ⊆ Z) :
    Tested S G f h v y r P u := by
  refine ⟨a.1,?_⟩
  intro o p e i
  obtain ⟨x,z⟩ := a.2 o p e i
  exact ⟨fun y => ⟨(x y).1,(x y).2.1,fun _ j b _ k c w => (x y).2.2 _ j b _ k c (s w)⟩,
    fun y => ⟨(z y).1,(z y).2.1,fun _ j b n _ k c m w => (z y).2.2 _ j b n _ k c m (s w)⟩⟩

lemma wealth (g : Roles S T f) (ord : Ordered S T h v) (m : Marked S T y)
    (ut : U ⊆ T) (b : supports S A U)
    (e : Stock S U f h v y d H L J M D r (P ∪ double A S h d w R) l) :
    Wealth S T f h v y d H L J M D r w R P l := by
  obtain ⟨G,W,loc,x,j,z,n⟩ := e
  refine ⟨G,W,loc.more ut,x,j,n.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro k i
  obtain ⟨ek,a⟩ := mem_filter.mp i
  have o : Ordered S U h v := fun _ t => ord _ (ut t)
  have y' : Marked S U y := fun _ t => m _ (ut t)
  exact mem_filter.mpr ⟨ek,a.less subset_union_left,
    all_joins a (g.restrict ut) o y' loc b z subset_union_right,
    fun _ ep _ eq ne v => a.avoids (g.restrict (loc.1.trans ut)) z ep eq ne
      (mem_union_left _ v)⟩

lemma wealth_loss (g : Roles S T f) (ord : Ordered S T h v) (m : Marked S T y)
    (ut : U ⊆ T) (b : supports S A U) :
    (T.filter fun l => ¬ Wealth S T f h v y d H L J M D r w R P l).card ≤
    T.card - U.card +
      (U.filter fun l => ¬ Stock S U f h v y d H L J M D r (P ∪ double A S h d w R) l).card := by
  rw [←card_sdiff_of_subset ut]
  refine le_trans (card_le_card ?_) (card_union_le ..)
  intro l i
  obtain ⟨lt,a⟩ := mem_filter.mp i
  by_cases e : l ∈ U
  · exact mem_union_right _ (mem_filter.mpr ⟨e,fun q => a (wealth g ord m ut b q)⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨lt,e⟩)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Tested.less
#print axioms OrchardRoots.Frame.wealth
#print axioms OrchardRoots.Frame.wealth_loss
