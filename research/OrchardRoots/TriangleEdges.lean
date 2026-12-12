import OutsideTriple

/-!
# Three supporting edges of an extra triple have to form a triangle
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

lemma Carries.orient (x : Carries S G f u p i j) (n : b ≠ c)
    (u₁ : i = b ∨ j = b) (u₂ : i = c ∨ j = c) : Carries S G f u p b c := by
  rcases u₁ with rfl|rfl <;> rcases u₂ with rfl|rfl
  · exact (n rfl).elim
  · exact x
  · exact x.rev
  exact (n rfl).elim

lemma Triple.completion (a : Triple S G f u l p q z)
    (x : Carries S G f u p i j) (b' : Carries S G f u q i b) :
    j ≠ b ∧ Carries S G f u z j b := by
  have n : j ≠ b := by
    rintro rfl
    exact a.pq (a.unique x b' a.one.2 a.two.2)
  obtain ⟨c,e,z'⟩ := carries a.three.1
  have j' := (a.share x.rev b' z').resolve_left x.ne
  have k' := (a.cycle.share b'.rev z' x)
  exact ⟨n,z'.orient n (j'.resolve_left n.symm)
    (k'.imp_right (fun y => y.resolve_right (not_or.mpr ⟨b'.ne,n⟩)))⟩

lemma Triple.triangle (a : Triple S G f u l p q z) :
    ∃ i j b, i ≠ j ∧ i ≠ b ∧ j ≠ b ∧ Carries S G f u p i j ∧
      ((Carries S G f u q i b ∧ Carries S G f u z j b) ∨
        (Carries S G f u z i b ∧ Carries S G f u q j b)) := by
  obtain ⟨i,j,x⟩ := carries a.one.1
  obtain ⟨s,t,b⟩ := carries a.two.1
  obtain ⟨k,l,c⟩ := carries a.three.1
  rcases a.share x b c with rfl|rfl|rfl|rfl
  · obtain ⟨n,d⟩ := a.completion x b
    exact ⟨_,_,_,x.ne,b.ne,n,x,Or.inl ⟨b,d⟩⟩
  · obtain ⟨n,d⟩ := a.completion x b.rev
    exact ⟨_,_,_,x.ne,b.rev.ne,n,x,Or.inl ⟨b.rev,d⟩⟩
  · obtain ⟨n,d⟩ := a.flip.completion x c
    exact ⟨_,_,_,x.ne,c.ne,n,x,Or.inr ⟨c,d⟩⟩
  obtain ⟨n,d⟩ := a.flip.completion x c.rev
  exact ⟨_,_,_,x.ne,c.rev.ne,n,x,Or.inr ⟨c.rev,d⟩⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Carries.orient
#print axioms OrchardRoots.Frame.Triple.completion
#print axioms OrchardRoots.Frame.Triple.triangle
