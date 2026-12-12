import MissingVertex

/-!
# An extra line sees at most one mark on any supporting line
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

structure Carries (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²) (u : Line × Line)
    (p : ℝ²) (i j : Fin 4) : Prop where
  ne : i ≠ j
  mem : p ∈ S
  onEdge : ∃ t ∈ G, On f u i j t ∧ p ∈ t

lemma Carries.rev (b : Carries S G f u p i j) : Carries S G f u p j i := by
  obtain ⟨t,m,a,x⟩ := b.onEdge
  exact ⟨b.ne.symm,b.mem,t,m,a.rev,x⟩

lemma Carries.edge (b : Carries S G f u p i j) :
    ∃ t ∈ edges G f u, On f u i j t ∧ p ∈ t := by
  obtain ⟨t,m,a,x⟩ := b.onEdge
  exact ⟨t,mem_filter.mpr ⟨m,i,j,b.ne,a⟩,a,x⟩

lemma Carries.mark (b : Carries S G f u p i j) : p ∈ marks S G f u := by
  obtain ⟨t,m,_,x⟩ := b.edge
  exact mem_filter.mpr ⟨b.mem,t,m,x⟩

lemma carries (m : p ∈ marks S G f u) : ∃ i j, Carries S G f u p i j := by
  obtain ⟨a,t,e,w⟩ := mem_filter.mp m
  obtain ⟨b,i,j,n,z⟩ := mem_filter.mp e
  exact ⟨i,j,n,a,t,b,z,w⟩

lemma Carries.inside (b : Carries S G f u p i j)
    (a : Tested S G f h v y r P u) (g : Roles S G f)
    (i' : i ≠ c) (j' : j ≠ c) : p ∈ grow S (base (read f u) c) := by
  obtain ⟨t,m,x,z⟩ := b.onEdge
  exact growing (basic _ i') (basic _ j') b.mem (by
    rw [line_through (g.physical _ m) (x.line g m).2 (x.rev.line g m).2 ((a.injective g).ne b.ne)]
    exact z)

structure Outside (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (u : Line × Line) (l : Line) : Prop where
  straight : Straight l
  absent : l ∉ edges G f u
  roles : Roles S G f
  free : Free S (read f u)
  good : ∃ h v y r P, Tested S G f h v y r P u

lemma Outside.separate (a : Outside S G f u l)
    (tE : t ∈ edges G f u) (pt : p ∈ t) (qt : q ∈ t)
    (pl : p ∈ l) (ql : q ∈ l) : p = q := by
  by_contra n
  have z := a.straight p pl q ql n
  rw [line_through (a.roles.physical _ (mem_filter.mp tE).1) pt qt n] at z
  exact a.absent (z ▸ tE)

lemma Outside.unique (a : Outside S G f u l)
    (x : Carries S G f u p i j) (b : Carries S G f u q i j)
    (pl : p ∈ l) (ql : q ∈ l) : p = q := by
  obtain ⟨t,e,z,pt⟩ := x.edge
  obtain ⟨s,m,w,qs⟩ := b.onEdge
  have n := match_edge a.roles (mem_filter.mp e).1 m x.ne z w
  exact a.separate e pt (n.symm ▸ qs) pl ql

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Carries.inside
#print axioms OrchardRoots.Frame.Outside.separate
#print axioms OrchardRoots.Frame.Outside.unique
