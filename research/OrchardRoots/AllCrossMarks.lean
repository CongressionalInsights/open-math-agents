import PermuteSlots
import CleanEdges

/-!
# The global point exclusions hold for every ordered pair in the quadrangle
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

def Edge (f : Line → Fin 4 → ℝ²) (u : Line × Line) (t : Line) :=
  ∃ i j, i ≠ j ∧ On f u i j t

def edges (G : Finset Line) (f : Line → Fin 4 → ℝ²) (u : Line × Line) :=
  G.filter (Edge f u)

def marks (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²) (u : Line × Line) :=
  S.filter fun p => ∃ t ∈ edges G f u, p ∈ t

lemma Tested.vertex (a : Tested S G f h v y r P u) (g : Roles S G f)
    (tG : t ∈ G) (sG : s ∈ G) (ij : i ≠ j) (ib : i ≠ b)
    (x : On f u i j t) (z : On f u i b s)
    (w : Clean S G P) (ep : p ∈ S) (pt : p ∈ t) (eq : q ∈ S) (qs : q ∈ s)
    (ne : p ≠ q) : (p,q) ∉ P := by
  by_cases jb : j = b
  · subst b
    have m := g.unique t tG s sG i j ij (x.1.trans z.1.symm) (x.2.trans z.2.symm)
    exact w t tG p ep pt q eq (m.symm ▸ qs) ne
  obtain ⟨_,m,b⟩ := a.adjacent tG sG ij ib x z jb
  by_cases e : p = f t i
  · exact w s sG p ep (by rw [e,m];exact (g.mark s sG i).2) q eq qs ne
  by_cases l : q = f t i
  · exact w t tG p ep pt q eq (by rw [l];exact (g.mark t tG i).2) ne
  exact b p ep pt e q eq qs l

lemma Tested.avoids (a : Tested S G f h v y r P u) (g : Roles S G f)
    (w : Clean S G P) (ep : p ∈ marks S G f u) (eq : q ∈ marks S G f u)
    (ne : p ≠ q) : (p,q) ∉ P := by
  obtain ⟨pS,t,tE,pt⟩ := mem_filter.mp ep
  obtain ⟨qS,s,sE,qs⟩ := mem_filter.mp eq
  obtain ⟨tG,i,j,n,x⟩ := mem_filter.mp tE
  obtain ⟨sG,b,c,m,z⟩ := mem_filter.mp sE
  by_cases ib : i = b
  · subst b;exact a.vertex g tG sG n m x z w pS pt qS qs ne
  by_cases ic : i = c
  · subst c;exact a.vertex g tG sG n m.symm x z.rev w pS pt qS qs ne
  by_cases jb : j = b
  · subst b;exact a.vertex g tG sG n.symm m x.rev z w pS pt qS qs ne
  by_cases jc : j = c
  · subst c;exact a.vertex g tG sG n.symm m.symm x.rev z.rev w pS pt qS qs ne
  exact (a.opposite tG sG n m x z ib ic jb jc).2.2 _ pS pt _ qS qs

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Tested.vertex
#print axioms OrchardRoots.Frame.Tested.avoids
