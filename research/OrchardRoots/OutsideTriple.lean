import SingleIncidence

/-!
# Extra collinear triples cannot use one of the four vertices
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

lemma Outside.others (a : Outside S G f u l) (m : p ∈ marks S G f u)
    (x : read f u i ∈ l) (pl : p ∈ l) (n : p ≠ read f u i) :
    p ∈ grow S (base (read f u) i) := by
  obtain ⟨j,b,c⟩ := carries m
  obtain ⟨_,_,_,_,_,t⟩ := a.good
  obtain ⟨k,e,o,w⟩ := c.edge
  have avoid (r) (s) (g : On f u r s k) : r ≠ i := by
    rintro rfl
    exact n (a.separate e w (g.line a.roles (mem_filter.mp e).1).2 pl x)
  exact c.inside t a.roles (avoid _ _ o) (avoid _ _ o.rev)

structure Triple (S : Finset ℝ²) (G : Finset Line) (f : Line → Fin 4 → ℝ²)
    (u : Line × Line) (l : Line) (p q z : ℝ²)  : Prop extends Outside S G f u l where
  one : p ∈ marks S G f u ∧ p ∈ l
  two : q ∈ marks S G f u ∧ q ∈ l
  three : z ∈ marks S G f u ∧ z ∈ l
  pq : p ≠ q
  qz : q ≠ z
  zp : z ≠ p

lemma Triple.cycle (a : Triple S G f u l p q z) : Triple S G f u l q z p :=
  ⟨a.toOutside,a.two,a.three,a.one,a.qz,a.zp,a.pq⟩

lemma Triple.flip (a : Triple S G f u l p q z) : Triple S G f u l p z q :=
  ⟨a.toOutside,a.one,a.three,a.two,a.zp.symm,a.qz.symm,a.pq.symm⟩

lemma Triple.extra (a : Triple S G f u l p q z) (i : Fin 4) : p ≠ read f u i := by
  rintro rfl
  have q' := a.others a.two.1 a.one.2 a.two.2 a.pq.symm
  have z' := a.others a.three.1 a.one.2 a.three.2 a.zp
  exact a.free.lower i (join_closed a.straight q' z' a.two.2 a.three.2 a.qz
    (mem_filter.mp a.one.1).1 a.one.2)

lemma Triple.need (a : Triple S G f u l p q z) (x : Carries S G f u p i j)
    (b : q ∈ grow S (base (read f u) i)) (c : z ∈ grow S (base (read f u) i)) : False := by
  have y := join_closed a.straight b c a.two.2 a.three.2 a.qz x.mem a.one.2
  obtain ⟨t,e,o,w⟩ := x.onEdge
  have s : Straight t := fun _ j _ k n => line_through (a.roles.physical _ e) j k n
  obtain ⟨m,v⟩ := o.line a.roles e
  apply a.free i
  exact join_closed s y (keep _ _ (keep _ _ (basic _ x.ne.symm))) w
    (o.rev.line a.roles e).2 (a.extra j) m v

lemma Triple.share (a : Triple S G f u l p q z) (x : Carries S G f u p i j)
    (b : Carries S G f u q i₁ j₁) (c : Carries S G f u z i₂ j₂) :
    i₁ = i ∨ j₁ = i ∨ i₂ = i ∨ j₂ = i := by
  obtain ⟨_,_,_,_,_,t⟩ := a.good
  by_contra! d
  exact a.need x (b.inside t a.roles d.1 d.2.1) (c.inside t a.roles d.2.2.1 d.2.2.2)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Outside.others
#print axioms OrchardRoots.Frame.Triple.extra
#print axioms OrchardRoots.Frame.Triple.need
#print axioms OrchardRoots.Frame.Triple.share
