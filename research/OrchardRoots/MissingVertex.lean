import CloseThree

/-!
# Closure from any three vertices cannot reach the fourth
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

def base (x : Quad) (i : Fin 4) := (univ.erase i).image x

lemma basic (x : Quad) (n : j ≠ i) : x j ∈ base x i :=
  mem_image.mpr ⟨j,mem_erase.mpr ⟨n,mem_univ _⟩,rfl⟩

lemma grow_mono (S : Finset ℝ²) (e : A ⊆ B) : grow S A ⊆ grow S B :=
  union_subset_union e (biUnion_subset_biUnion_of_subset_left _ (product_subset_product e e))

lemma basic_cover (x : Quad) (o : Order4) (p : Function.Surjective o) :
    base x (o 3) ⊆ {x (o 0),x (o 1),x (o 2)} := by
  intro a i
  obtain ⟨j,k,rfl⟩ := mem_image.mp i
  have n := (mem_erase.mp k).1
  obtain ⟨r,rfl⟩ := p j
  fin_cases r
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_insert_self ..)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  exact (n rfl).elim

def Free (S : Finset ℝ²) (x : Quad) :=
  ∀ i, x i ∉ grow S (grow S (grow S (base x i)))

lemma Selected.free (a : Selected S G f h v y d r w R P (extend3 S) u) : Free S (read f u) := by
  intro i
  let b := Equiv.swap (3 : Fin 4) i
  have z : b 3 = i := Equiv.swap_apply_left _ _
  have e := basic_cover (read f u) b b.surjective
  rw [z] at e
  intro j
  apply a.2
  refine ⟨b,b.surjective,Or.inl ?_⟩
  unfold extraBan
  rw [z]
  exact grow_mono S (grow_mono S (grow_mono S e)) j

lemma Free.lower (b : Free S x) (i : Fin 4) :
    x i ∉ grow S (grow S (base x i)) := fun c => b i (keep _ _ c)

def Straight (l : Line) :=
  ∀ p ∈ l, ∀ q ∈ l, p ≠ q → line[ℝ,p,q] = l

lemma straight_of_pair (p q : ℝ²) : Straight line[ℝ,p,q] := by
  intro _ a _ b n
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne a b n

lemma join_closed (g : Straight l) (a : p ∈ A) (b : q ∈ A) (i : p ∈ l) (j : q ∈ l)
    (n : p ≠ q) (k : z ∈ S) (r : z ∈ l) : z ∈ grow S A :=
  growing a b k (by rw [g _ i _ j n];exact r)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.basic_cover
#print axioms OrchardRoots.Frame.Selected.free
#print axioms OrchardRoots.Frame.straight_of_pair
#print axioms OrchardRoots.Frame.join_closed
