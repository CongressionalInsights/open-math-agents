import TestedFrame

/-!
# Putting two edges of any orientation into consecutive slots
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

lemma perm4 (i j b c : Fin 4) (ij : i ≠ j) (ib : i ≠ b) (ic : i ≠ c)
    (jb : j ≠ b) (jc : j ≠ c) (bc : b ≠ c) : Function.Surjective (![i,j,b,c] : Order4) := by
  intro x
  by_cases e : i = x
  · exact ⟨0,e⟩
  by_cases a : j = x
  · exact ⟨1,a⟩
  by_cases d : b = x
  · exact ⟨2,d⟩
  exact ⟨3,show c = x by omega⟩

lemma fourth (i j b : Fin 4) (ij : i ≠ j) (ib : i ≠ b) (jb : j ≠ b) :
    ∃ c : Fin 4, Function.Surjective (![i,j,b,c] : Order4) := by
  have y : ∃ c : Fin 4, i ≠ c ∧ j ≠ c ∧ b ≠ c := by
    by_contra! h
    have e := h 0
    have a := h 1
    have x := h 2
    have d := h 3
    omega
  obtain ⟨c,ic,jc,bc⟩ := y
  exact ⟨c,perm4 i j b c ij ib ic jb jc bc⟩

lemma On.rev (e : On f u i j t) : On f u j i t := ⟨e.2,e.1⟩

lemma Tested.opposite (a : Tested S G f h v y r P u)
    (lt : t ∈ G) (ks : s ∈ G) (ij : i ≠ j) (bc : b ≠ c)
    (x : On f u i j t) (z : On f u b c s)
    (ib : i ≠ b) (ic : i ≠ c) (jb : j ≠ b) (jc : j ≠ c) : Opposite S h v y r P t s :=
  (a.2 _ (perm4 i j b c ij ib ic jb jc bc) (t,s) (mem_product.mpr ⟨lt,ks⟩)).1 ⟨x,z⟩

lemma Tested.adjacent (a : Tested S G f h v y r P u)
    (lt : t ∈ G) (ks : s ∈ G) (ij : i ≠ j) (ib : i ≠ b)
    (x : On f u i j t) (z : On f u i b s) (jb : j ≠ b) : Next S f P i t s := by
  obtain ⟨c,perm⟩ := fourth i j b ij ib jb
  exact (a.2 _ perm (t,s) (mem_product.mpr ⟨lt,ks⟩)).2 ⟨x,z⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.perm4
#print axioms OrchardRoots.Frame.fourth
#print axioms OrchardRoots.Frame.Tested.opposite
#print axioms OrchardRoots.Frame.Tested.adjacent
