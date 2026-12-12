import VisiblePoints
import NearDensity

/-!
# Point content and actual events in a whole sign ball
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

def view (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d : ℕ) (l : Line) :=
  T.filter fun k => Belt.dist (code S h v y l) (code S h v y k) ≤ d

def pool (S : Finset ℝ²) (h : ℝ) (v : Line → ℝ) (y : Line → ℝ²) (d : ℕ) (l : Line) :=
  visible S h (code S h v y l) d

lemma localized (o : Ordered S T h v) (mark : Marked S T y)
    (e : k ∈ view S T h v y d l) :
    k ∈ T ∧ (code S h v y l ∆ code S h v y k ⊆ pool S h v y d l) ∧
      ∀ a ∈ S, a ∈ k → a ∈ pool S h v y d l := by
  obtain ⟨i,b⟩ := mem_filter.mp e
  refine ⟨i,visibility b,?_⟩
  intro a j g
  refine mem_filter.mpr ⟨j,v k,?_⟩
  rw [←change_mark o mark i j g]
  exact b

lemma pool_count (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d : ℕ) :
    ∑ l ∈ T, (pool S h v y d l).card = ∑ p ∈ S, (sight S T h v y p d).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun l p => ∃ t, Belt.dist (code S h v y l) (seen h S p t) ≤ d)

lemma view_count (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d : ℕ) :
    (neighbors S T h v y d).card = ∑ l ∈ T, (view S T h v y d l).card := by
  unfold neighbors view
  rw [card_filter,sum_product]
  exact sum_congr rfl fun l _ => (card_filter ..).symm

theorem few_large (K : ℕ) (kp : 0 < K) :
    ∃ M H : ℕ, 0 < M ∧ 0 < H ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {d : ℕ}
        {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, M ≤ S.card → M ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v → Marked S T y →
        K*(T.filter fun l => H*d < (pool S h v y d l).card).card ≤ S.card^2 := by
  obtain ⟨M,L,mp,lp,size⟩ := sight_size
  refine ⟨M,K*L,mp,by positivity,?_⟩
  intro S T d v h y ms md cap u sub o mark
  let U := T.filter fun l => K*L*d < (pool S h v y d l).card
  have b : K*L*d*U.card ≤ ∑ l ∈ T, (pool S h v y d l).card := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact (sum_le_sum fun _ e => (mem_filter.mp e).2.le).trans (sum_le_sum_of_subset (filter_subset ..))
  rw [pool_count] at b
  have t := b.trans (sum_le_sum (fun p _ => size (a := p) ms md cap u sub o mark))
  rw [sum_const,smul_eq_mul] at t
  have dp := mp.trans_le md
  apply Nat.le_of_mul_le_mul_left _ (show 0 < L*d by positivity)
  calc
    _ = K*L*d*U.card := by unfold U;ring
    _ ≤ _ := t
    _ = _ := by ring

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.localized
#print axioms OrchardRoots.Flow.pool_count
#print axioms OrchardRoots.Flow.view_count
#print axioms OrchardRoots.Flow.few_large
