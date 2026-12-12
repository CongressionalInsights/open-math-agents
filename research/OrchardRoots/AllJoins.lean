import AllCrossMarks

/-!
# Every marked pair on the six supporting lines has a nearby join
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

lemma held (a : supports S A T) (g : G ⊆ T) :
    marks S G f u ⊆ A := by
  intro p i
  obtain ⟨ps,l,e,pl⟩ := mem_filter.mp i
  exact (a l (g (mem_filter.mp e).1)).2 p ps pl

lemma watches (ord : Ordered S T h v) (m : Marked S T y)
    (loc : Locale S T G W h v y d H) (el : l ∈ G) :
    marks S G f u ⊆ visible S h (code S h v y l) (2*d) := by
  intro p e
  obtain ⟨ps,k,i,pk⟩ := mem_filter.mp e
  have ek := (mem_filter.mp i).1
  refine mem_filter.mpr ⟨ps,v k,?_⟩
  rw [←Flow.change_mark ord m (loc.1 ek) ps pk]
  exact loc.2.2.2.2 l el k ek

def Controls (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (d w R : ℕ) (u : Line × Line) :=
  ∀ p ∈ marks S G f u, ∀ q ∈ marks S G f u, p ≠ q →
    confined S h (2*d) R p q ∧ confined S h w R p q ∧
    ∀ l ∈ G, dist (code S h v y l) (join S h p q) ≤ R*(2*d)

def double (A S : Finset ℝ²) (h : ℝ) (d w R : ℕ) :=
  failing A S h (2*d) R ∪ failing A S h w R

lemma all_joins (a : Tested S G f h v y r P u) (g : Roles S T f)
    (ord : Ordered S T h v) (m : Marked S T y)
    (loc : Locale S T G W h v y d H) (b : supports S A T)
    (clean : Clean S G P) (sup : double A S h d w R ⊆ P) : Controls S G f h v y d w R u := by
  intro p ep q eq ne
  have i := held b loc.1 ep
  have j := held b loc.1 eq
  have e : (p,q) ∉ double A S h d w R :=
    fun t => a.avoids (g.restrict loc.1) clean ep eq ne (sup t)
  have t : confined S h (2*d) R p q := by
    by_contra no
    exact e (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨i,j⟩,ne,no⟩))
  refine ⟨t,?_,?_⟩
  · by_contra no
    exact e (mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨i,j⟩,ne,no⟩))
  intro l el
  exact t _ (filter_subset ..) (watches ord m loc el ep) (watches ord m loc el eq)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.held
#print axioms OrchardRoots.Frame.watches
#print axioms OrchardRoots.Frame.all_joins
