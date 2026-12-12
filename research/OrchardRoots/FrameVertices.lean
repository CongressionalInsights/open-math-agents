import FullSelection

/-!
# The four vertices of every retained quadrangle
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

def vertices (f : Line → Fin 4 → ℝ²) (u : Line × Line) :=
  (univ : Finset (Fin 4)).image (read f u)

lemma Tested.injective (a : Tested S G f h v y r P u) (g : Roles S G f) :
    Function.Injective (read f u) := by
  intro i j eq
  obtain ⟨t,k,x,z⟩ := every_edge a.1 i j
  exact g.different t k (x.trans (eq.trans z.symm))

lemma Tested.four (a : Tested S G f h v y r P u) (g : Roles S G f) :
    (vertices f u).card = 4 := by
  rw [vertices,card_image_of_injective _ (a.injective g),card_univ,Fintype.card_fin]

lemma Tested.includes (a : Tested S G f h v y r P u) (g : Roles S G f) :
    vertices f u ⊆ marks S G f u := by
  intro p e
  obtain ⟨i,_,rfl⟩ := mem_image.mp e
  obtain ⟨j,n⟩ := exists_ne i
  obtain ⟨t,k,x⟩ := every_edge a.1 i j
  have b := g.mark _ k i
  rw [x.1] at b
  exact mem_filter.mpr ⟨b.1,t,mem_filter.mpr ⟨k,i,j,n.symm,x⟩,b.2⟩

lemma On.line (x : On f u i j t) (g : Roles S G f) (lt : t ∈ G) :
    read f u i ∈ S ∧ read f u i ∈ t := by
  rw [←x.1]
  exact g.mark _ lt _

lemma Tested.only (a : Tested S G f h v y r P u) (g : Roles S G f)
    (lt : t ∈ G) (ij : i ≠ j) (x : On f u i j t) (mem : read f u b ∈ t) :
    b = i ∨ b = j := by
  by_contra! z
  obtain ⟨s,ks,v⟩ := every_edge a.1 i b
  have n := (a.adjacent lt ks ij z.1.symm x v z.2.symm).1
  have k := (a.injective g).ne z.1.symm
  exact n ((line_through (g.physical _ lt) (x.line g lt).2 mem k).symm.trans
    (line_through (g.physical _ ks) (v.line g ks).2 (v.rev.line g ks).2 k))

lemma Tested.same (a : Tested S G f h v y r P u) (g : Roles S G f)
    (lt : t ∈ G) (ij : i < j) (bc : b < c)
    (x : On f u i j t) (z : On f u b c t) : i = b ∧ j = c := by
  have v := a.only g lt ij.ne x (z.line g lt).2
  have w := a.only g lt ij.ne x (z.rev.line g lt).2
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Tested.injective
#print axioms OrchardRoots.Frame.Tested.four
#print axioms OrchardRoots.Frame.Tested.includes
#print axioms OrchardRoots.Frame.Tested.only
#print axioms OrchardRoots.Frame.Tested.same
