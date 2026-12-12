import PairTaxes

/-!
# All nine nonpivot pairs on adjacent supporting lines avoid the exclusions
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

def Next (S : Finset ℝ²) (f : Line → Fin 4 → ℝ²) (P : Finset (ℝ² × ℝ²)) (i : Fin 4)
    (l k : Line) :=
  l ≠ k ∧ f l i = f k i ∧
    ∀ p ∈ S, p ∈ l → p ≠ f l i → ∀ q ∈ S, q ∈ k → q ≠ f l i → (p,q) ∉ P

lemma hits_next (s : Roles S T f) (g : Good S h) (o : Ordered S T h v)
    (mark : Marked S T y) (el : l ∈ T) (ek : k ∈ T) (eq : f k i = f l i)
    (near : dist (code S h v y l) (code S h v y k) ≤ 2*d) (lt : v k < v l)
    (ep : p ∈ S) (pl : p ∈ l) (pn : p ≠ f l i) (eq' : q ∈ S) (qk : q ∈ k)
    (qn : q ≠ f l i) (z : (p,q) ∈ P) : (l,k) ∈ charged S T v f d P := by
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_product.mpr ⟨el,ek⟩,
    close_rank s g o mark el ek eq near lt,p,ep,pl,pn,q,mem_filter.mpr ⟨eq',z⟩,eq',qk,qn⟩⟩

lemma unblocked (s : Roles S T f) (g : Good S h) (o : Ordered S T h v)
    (mark : Marked S T y) (el : l ∈ T) (ek : k ∈ T) (eq : f k i = f l i)
    (near : dist (code S h v y l) (code S h v y k) ≤ 2*d)
    (out : (l,k) ∉ forbidden S T v f d P) : Next S f P i l k := by
  have ne : l ≠ k := fun z => out (mem_union_left _ (mem_diag.mpr ⟨el,z⟩))
  refine ⟨ne,eq.symm,?_⟩
  intro p ep pl pn q eq' qk qn b
  rcases lt_trichotomy (v k) (v l) with z|z|z
  · exact out (mem_union_right _ (mem_union_left _
      (hits_next s g o mark el ek eq near z ep pl pn eq' qk qn b)))
  · have t := (s.mark k ek i).2
    rw [eq] at t
    exact ne (o.unique s.physical (s.mark l el i).1 el (s.mark l el i).2 ek t z.symm)
  rw [Belt.flip] at near
  rw [← eq] at pn qn
  exact out (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(k,l),
    hits_next s g o mark ek el eq.symm near z eq' qk qn ep pl pn
      (mem_image.mpr ⟨(p,q),b,rfl⟩),rfl⟩)))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.hits_next
#print axioms OrchardRoots.Frame.unblocked
