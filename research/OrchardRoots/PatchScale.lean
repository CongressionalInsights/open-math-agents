import PatchCost

/-!
# Finding an entire dense sign ball with boundedly many visible wires
-/

namespace OrchardRoots.Flow
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked)
open Zone (Good relative budget)
open Broad (seen Shallow)
open Freeze (touches)
open Belt (dist triangle)
open scoped symmDiff

variable {S A B Q X Y : Finset ℝ²} {T U V W : Finset Line}
  {x y z : Line → ℝ²} {p q a : ℝ²} {l j k : Line} {h : ℝ} {v : Line → ℝ}
  {m n d H L M K C R : ℕ} {E : ℝ² → Finset ℝ²} {s t : ℝ}
variable {P G F : Finset (Line × Line)} {w : Line × Line} {J : ℕ}

open Broad (along along_paint)
open Zone (Wires)
open Belt (paint region spot)
variable {b c u₀ : ℝ²}
open Roof (Ray read Sep under Over)
variable {a₀ : Ray} {O R Z : Finset Ray} {N : ℕ}
variable {D b I : ℕ}

lemma center (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (sub : ∀ l ∈ T, l ∈ four S) (mark : Marked S T y) (dense : S.card^2 ≤ C*T.card)
    (dp : 26 ≤ D) (ds : D ≤ S.card) (v : Line → ℝ) :
    ∃ l ∈ T, D^2 ≤ scaleCost C*(view S T h v y D l).card := by
  have bp : 0 < S.card := by omega
  have t : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((show 0 < S.card^2 by positivity).trans_le dense))
  refine dense_row _ bp (physical sub) t (near_density u cap mark dense dp ds v) ?_
  intro l k e
  obtain ⟨i,w⟩ := mem_filter.mp e
  obtain ⟨a,b⟩ := mem_product.mp i
  exact ⟨a,mem_filter.mpr ⟨b,w⟩⟩

theorem patch_scale (C : ℕ) (cp : 0 < C) :
    ∃ J H : ℕ, 0 < J ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {D : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, J ≤ D → D ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h →
        (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y → S.card^2 ≤ C*T.card →
        ∃ (B : Finset ℝ²) (U : Finset Line) (X : Finset ℝ²), U ⊆ T ∧ Patch S B U X h v y ∧
          B.card ≤ H*D ∧ D^2 ≤ scaleCost (2*C)*U.card := by
  obtain ⟨M,H,_,hp,w⟩ := few_large (2*C) (by positivity)
  refine ⟨M+26,H,by omega,hp,?_⟩
  intro S T D v h y jd ds cap u sub o mark dense
  let Z := T.filter fun l => H*D < (pool S h v y D l).card
  have small : 2*C*Z.card ≤ S.card^2 :=
    w (by omega) (by omega) cap u sub o mark
  let W := T \ Z
  have den : S.card^2 ≤ 2*C*W.card := by
    have a : T.card = W.card+Z.card := (card_sdiff_add_card_eq_card (filter_subset ..)).symm
    have b := Nat.mul_le_mul_left 2 dense
    rw [←mul_assoc,a,mul_add] at b
    omega
  have wt : W ⊆ T := sdiff_subset
  have mw : Marked S W y := fun _ i => mark _ (wt i)
  have ow : Ordered S W h v := fun _ i => o _ (wt i)
  obtain ⟨l,i,a⟩ := center u cap (fun j e => sub _ (wt e)) mw den (by omega : 26 ≤ D) ds v
  obtain ⟨el,b⟩ := mem_sdiff.mp i
  exact ⟨_,_,_,(filter_subset ..).trans wt,patch ow mw l D,
    le_of_not_gt fun n => b (mem_filter.mpr ⟨el,n⟩),a⟩

lemma expanded {a b z : ℕ} (le : a^2 ≤ z*b^2) : a ≤ z*b := by
  have sz : a^2 ≤ (z*b)^2 := by
    rw [mul_pow]
    exact le.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
  by_contra! c
  rw [sq,sq] at sz
  exact (Nat.mul_self_lt_mul_self c).not_ge sz

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.center
#print axioms OrchardRoots.Flow.patch_scale
#print axioms OrchardRoots.Flow.expanded
