import AllVetoes

/-!
# A bound for each of the two exclusions in a fixed slot order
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

lemma extra_count (g : Unique T f) (b : Function.Surjective o)
    (a : ∀ p q z, (Λ p q z).card ≤ M) :
    (markedIn W T f (extraBan Λ o)).card ≤ W.card^3*M := by
  let V := W ×ˢ W ×ˢ W
  let U := fun w : ℝ² × ℝ² × ℝ² => {w} ×ˢ Λ w.1 w.2.1 w.2.2
  let idx := fun u => ((read f u (o 0),read f u (o 1),read f u (o 2)),read f u (o 3))
  have x : (markedIn W T f (extraBan Λ o)).card ≤ (V.biUnion U).card := by
    apply card_le_card_of_injOn idx
    · intro u i
      obtain ⟨_,r,t⟩ := mem_filter.mp i
      exact mem_biUnion.mpr ⟨(idx u).1,
        mem_product.mpr ⟨r _,mem_product.mpr ⟨r _,r _⟩⟩,mem_product.mpr ⟨mem_singleton_self _,t⟩⟩
    intro u i v j e
    obtain ⟨l₀,l₃⟩ := Prod.mk.inj e
    obtain ⟨l₁,l₂⟩ := Prod.mk.inj l₀
    exact ordered_inj g b (mem_filter.mp i).1 (mem_filter.mp j).1 l₁
      (Prod.mk.inj l₂).1 (Prod.mk.inj l₂).2 l₃
  rw [show W.card^3 = V.card by unfold V;rw [card_product,card_product];ring]
  exact x.trans (card_biUnion_le_card_mul _ _ _ (fun _ _ => by
    unfold U;rw [card_product,card_singleton,one_mul];exact a ..))

lemma cut_count (g : Unique T f) (b : Function.Surjective o)
    (a : ∀ p, (badPairs (W.image chart) (chart p)).card ≤ M) :
    (markedIn W T f (cutBan o)).card ≤ W.card^2*M := by
  let V := W ×ˢ W
  let U := fun w : ℝ² × ℝ² => {w} ×ˢ badPairs (W.image chart) (chart w.1)
  let idx := fun u =>
    ((read f u (o 0),read f u (o 3)),chart (read f u (o 1)),chart (read f u (o 2)))
  have x : (markedIn W T f (cutBan o)).card ≤ (V.biUnion U).card := by
    apply card_le_card_of_injOn idx
    · intro u i
      obtain ⟨_,r,t⟩ := mem_filter.mp i
      exact mem_biUnion.mpr ⟨(idx u).1,mem_product.mpr ⟨r _,r _⟩,
        mem_product.mpr ⟨mem_singleton_self _,t⟩⟩
    intro u i v j e
    obtain ⟨l,k⟩ := Prod.mk.inj e
    obtain ⟨l₀,l₃⟩ := Prod.mk.inj l
    exact ordered_inj g b (mem_filter.mp i).1 (mem_filter.mp j).1 l₀
      (chart.injective (Prod.mk.inj k).1) (chart.injective (Prod.mk.inj k).2) l₃
  rw [show W.card^2 = V.card by unfold V;rw [sq,card_product]]
  exact x.trans (card_biUnion_le_card_mul _ _ _ (fun _ _ => by
    unfold U;rw [card_product,card_singleton,one_mul];exact a _))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.extra_count
#print axioms OrchardRoots.Frame.cut_count
