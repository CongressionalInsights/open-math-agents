import FrameEdges

/-!
# The twelve additional marks are all distinct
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

lemma extra_distinct (g : Roles S G f) (lt : t ∈ G) (ks : s ∈ G)
    (pt : p ∈ extras S f u t) (ps : p ∈ s)
    (xt : On f u i j t) (xs : On f u i b s) : t = s := by
  obtain ⟨x,y⟩ := mem_sdiff.mp pt
  have ne : p ≠ read f u i := fun a => y (mem_image.mpr ⟨i,mem_univ _,a.symm⟩)
  exact (line_through (g.physical _ lt) (mem_filter.mp x).2 (xt.line g lt).2 ne).symm.trans
    (line_through (g.physical _ ks) ps (xs.line g ks).2 ne)

lemma Tested.disjoint (a : Tested S G f h v y r P u) (g : Roles S G f) :
    Set.PairwiseDisjoint (↑(edges G f u)) (extras S f u) := by
  intro t x s z ne
  obtain ⟨lt,i,j,n,xt⟩ := mem_filter.mp x
  obtain ⟨ks,b,c,m,xs⟩ := mem_filter.mp z
  apply disjoint_left.mpr
  intro p e k
  obtain ⟨ps,pt⟩ := mem_filter.mp (mem_sdiff.mp e).1
  have l := (mem_filter.mp (mem_sdiff.mp k).1).2
  have w {i j b} := extra_distinct (i := i) (j := j) (b := b) g lt ks e l
  by_cases ib : i = b
  · subst b;exact ne (w xt xs)
  by_cases ic : i = c
  · subst c;exact ne (w xt xs.rev)
  by_cases jb : j = b
  · subst b;exact ne (w xt.rev xs)
  by_cases jc : j = c
  · subst c;exact ne (w xt.rev xs.rev)
  exact (a.opposite lt ks n m xt xs ib ic jb jc).1 p ps pt p ps l rfl

lemma Tested.twelve (a : Tested S G f h v y r P u) (g : Roles S G f) :
    (marks S G f u \ vertices f u).card = 12 := by
  have e : marks S G f u \ vertices f u = (edges G f u).biUnion (extras S f u) := by
    ext p
    constructor
    · intro i
      obtain ⟨e,n⟩ := mem_sdiff.mp i
      obtain ⟨ps,l,t,j⟩ := mem_filter.mp e
      exact mem_biUnion.mpr ⟨l,t,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ps,j⟩,n⟩⟩
    intro i
    obtain ⟨l,t,z⟩ := mem_biUnion.mp i
    obtain ⟨j,n⟩ := mem_sdiff.mp z
    obtain ⟨ps,pl⟩ := mem_filter.mp j
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ps,l,t,pl⟩,n⟩
  rw [e,card_biUnion (a.disjoint g),sum_congr rfl (fun t j => a.extra_count g (t := t) j),
    sum_const,a.six g]
  rfl

theorem Tested.sixteen (a : Tested S G f h v y r P u) (g : Roles S G f) :
    (marks S G f u).card = 16 := by
  have w := a.twelve g
  rw [card_sdiff_of_subset (a.includes g),a.four g] at w
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Tested.disjoint
#print axioms OrchardRoots.Frame.Tested.twelve
#print axioms OrchardRoots.Frame.Tested.sixteen
