import ExceptionalCenters
import SparseTransversals

/-!
# Excluding a short list at the fourth slot and all three-side cuts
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

def extraBan (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) (o : Order4) : Ban :=
  fun _ x => x (o 3) ∈ Λ (x (o 0)) (x (o 1)) (x (o 2))

def cutBan (o : Order4) : Ban :=
  fun W x => (chart (x (o 1)),chart (x (o 2))) ∈
    badPairs (W.image chart) (chart (x (o 0)))

def veto (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) : Ban :=
  fun W x => ∃ o : Order4, Function.Surjective o ∧ (extraBan Λ o W x ∨ cutBan o W x)

lemma veto_increases (S : Finset ℝ²) (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²) :
    Increasing S (veto Λ) := by
  intro A B i _ x t
  obtain ⟨o,b,d|d⟩ := t
  · exact ⟨o,b,Or.inl d⟩
  obtain ⟨e,p,ep,q,eq,z,ez,u⟩ := mem_filter.mp d
  have k := image_mono chart i
  exact ⟨o,b,Or.inr (mem_filter.mpr ⟨product_subset_product k k e,p,k ep,q,k eq,z,k ez,u⟩)⟩

lemma ordered_inj (g : Unique T f) (b : Function.Surjective o) (i : u ∈ T ×ˢ T)
    (j : e ∈ T ×ˢ T) (l₀ : read f u (o 0) = read f e (o 0))
    (l₁ : read f u (o 1) = read f e (o 1)) (l₂ : read f u (o 2) = read f e (o 2))
    (l₃ : read f u (o 3) = read f e (o 3)) : u = e := by
  apply remembers g i j
  intro a
  obtain ⟨p,rfl⟩ := b a
  fin_cases p
  · exact l₀
  · exact l₁
  · exact l₂
  exact l₃

lemma all_vetoes (W : Finset ℝ²) (T : Finset Line) (f : Line → Fin 4 → ℝ²)
    (Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²)
    (e : ∀ o : Order4, Function.Surjective o →
      (markedIn W T f (extraBan Λ o)).card ≤ m)
    (c : ∀ o : Order4, Function.Surjective o →
      (markedIn W T f (cutBan o)).card ≤ n) :
    (markedIn W T f (veto Λ)).card ≤ 256*(m+n) := by
  let I := univ.filter (fun o : Order4 => Function.Surjective o)
  let U := fun o => markedIn W T f (extraBan Λ o) ∪ markedIn W T f (cutBan o)
  have i : markedIn W T f (veto Λ) ⊆ I.biUnion U := by
    intro u a
    obtain ⟨j,t,o,w,r⟩ := mem_filter.mp a
    refine mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,w⟩,?_⟩
    exact r.elim (fun x => mem_union_left _ (mem_filter.mpr ⟨j,t,x⟩))
      (fun x => mem_union_right _ (mem_filter.mpr ⟨j,t,x⟩))
  have b : I.card ≤ 256 :=
    (card_le_card (filter_subset ..)).trans_eq (by simp [Order4])
  refine (card_le_card i).trans ((card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ b))
  intro o p
  exact (card_union_le ..).trans (Nat.add_le_add (e o (mem_filter.mp p).2) (c o (mem_filter.mp p).2))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.veto_increases
#print axioms OrchardRoots.Frame.ordered_inj
#print axioms OrchardRoots.Frame.all_vetoes
