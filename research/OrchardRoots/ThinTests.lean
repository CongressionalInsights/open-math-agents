import DensePool

/-!
# Transferring a sparse four-vertex test to sign neighborhoods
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

def markedIn (W : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²) (Y : Ban) :=
  (T ×ˢ T).filter fun u => (∀ i, read f u i ∈ W) ∧ Y W (read f u)

def costs (S : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (d : ℕ) (Y : Ban) (l : Line) :=
  (view S T h v y (2*d) l).filter fun k => Y (pool S h v y (2*d) l) (read f (l,k))

def Increasing (S : Finset ℝ²) (Y : Ban) :=
  ∀ {A B : Finset ℝ²}, A ⊆ B → B ⊆ S → ∀ x, Y A x → Y B x

lemma near_labels (g : Roles S T f) (o : Ordered S T h v) (m : Marked S T y)
    (el : l ∈ T) (near : k ∈ view S T h v y (2*d) l) :
    ∀ i, read f (l,k) i ∈ pool S h v y (2*d) l := by
  have own : l ∈ view S T h v y (2*d) l := mem_filter.mpr ⟨el,by rw [Glass.distance,symmDiff_self];exact Nat.zero_le _⟩
  intro i
  unfold read
  split
  · exact (Flow.localized o m own).2.2 _ (g.mark _ el i).1 (g.mark _ el i).2
  have z := g.mark _ (mem_filter.mp near).1 i
  exact (Flow.localized o m near).2.2 _ z.1 z.2

lemma total_cost (g : Roles S T f) (o : Ordered S T h v) (m : Marked S T y)
    (up : Increasing S Y) (sub : W ⊆ S) (ut : U ⊆ T)
    (hold : ∀ l ∈ U, pool S h v y (2*d) l ⊆ W) :
    ∑ l ∈ U, (costs S T f h v y d Y l).card ≤ (markedIn W T f Y).card := by
  let B := fun l => costs S T f h v y d Y l
  have z : ∑ l ∈ U, (B l).card = ((U ×ˢ T).filter fun e => e.2 ∈ B e.1).card := by
    rw [card_filter,sum_product]
    refine sum_congr rfl ?_
    intro l _
    have b : T.filter (· ∈ B l) = B l :=
      (filter_mem_eq_inter ..).trans (inter_eq_right.mpr ((filter_subset ..).trans (filter_subset ..)))
    exact (congrArg card b.symm).trans (card_filter ..)
  refine z.le.trans (card_le_card ?_)
  rintro ⟨l,k⟩ e
  obtain ⟨i,j⟩ := mem_filter.mp e
  obtain ⟨el,ek⟩ := mem_product.mp i
  obtain ⟨near,w⟩ := mem_filter.mp j
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ut el,ek⟩,
    fun a => hold _ el (near_labels g o m (ut el) near a),up (hold _ el) sub _ w⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.near_labels
#print axioms OrchardRoots.Frame.total_cost
