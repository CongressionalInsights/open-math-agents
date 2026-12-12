import SelectFrames

/-!
# Bounded iterations of joining sample points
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

def grow (S A : Finset ℝ²) :=
  A ∪ (A ×ˢ A).biUnion fun p => hitsOf S line[ℝ,p.1,p.2]

lemma line_size (cap : NonCollinearFor 5 (S : Set ℝ²)) (p q : ℝ²) :
    (hitsOf S line[ℝ,p,q]).card ≤ 4 := by
  rw [←card_image_of_injective _ chart.injective]
  refine Motion.capped_of_green (cap_chart cap Subset.rfl) _
    (image_mono _ (filter_subset ..)) (chart p) (chart q - chart p) ?_
  intro x i
  obtain ⟨u,w,rfl⟩ := mem_image.mp i
  obtain ⟨s,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (line_chart (mem_filter.mp w).2)
  exact ⟨s,by rw [←e,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm]⟩

def priceStep (m : ℕ) := m + m^2*4

lemma grown (cap : NonCollinearFor 5 (S : Set ℝ²)) (b : A.card ≤ n) :
    (grow S A).card ≤ priceStep n := by
  refine (card_union_le ..).trans (Nat.add_le_add b ?_)
  have e : (A ×ˢ A).card ≤ n^2 := by
    rw [card_product,sq]
    exact Nat.mul_le_mul b b
  exact (card_biUnion_le_card_mul _ _ _ (fun _ _ => line_size cap _ _)).trans
    (Nat.mul_le_mul_right _ e)

lemma keep (S A : Finset ℝ²) : A ⊆ grow S A := subset_union_left

lemma growing (a : p ∈ A) (b : q ∈ A) (xs : z ∈ S) (l : z ∈ line[ℝ,p,q]) :
    z ∈ grow S A :=
  mem_union_right _ (mem_biUnion.mpr ⟨(p,q),mem_product.mpr ⟨a,b⟩,mem_filter.mpr ⟨xs,l⟩⟩)

def extend3 (S : Finset ℝ²) (p q z : ℝ²) :=
  grow S (grow S (grow S {p,q,z}))

def bound3 := priceStep (priceStep (priceStep 3))

lemma extend3_size (cap : NonCollinearFor 5 (S : Set ℝ²)) (a b c : ℝ²) :
    (extend3 S a b c).card ≤ bound3 := by
  refine grown cap (grown cap (grown cap ?_))
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_insert_le ..).trans (Nat.add_le_add_right (card_singleton _).le 1)) 1)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.line_size
#print axioms OrchardRoots.Frame.grown
#print axioms OrchardRoots.Frame.growing
#print axioms OrchardRoots.Frame.extend3_size
