import PrivateViews

/-!
# All sign balls are small on sets of high four-point degree
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked position)
open Zone (Good budget)
open Gap (index)
open OneCurve (key serial group friends)
open Broad (collisions Conflict seen)
open Belt (dist triangle)
open OrchardRoots.Flow (visible)
open scoped symmDiff
variable {S X Y : Finset ℝ²} {T U : Finset Line} {p q a : ℝ²}
    {y x z : Line → ℝ²} {l j k : Line} {v : Line → ℝ} {u h w s t b c : ℝ}
    {d g m n C J K N : ℕ} {B A : Line → ℕ}

open Track (star Busy)
variable {R : ℕ}

lemma meetings {A : Finset ℝ²} (a : A ⊆ S) (sub : ∀ l ∈ T, l ∈ four S)
    (busy : Busy S T R) :
    A.card*S.card ≤ R*((T.filter fun l => ∃ p ∈ A, p ∈ l).card*4) := by
  let U := T.filter fun l => ∃ p ∈ A, p ∈ l
  have cost (p : ℝ²) (i : p ∈ A) : S.card ≤ R*(U.filter fun l => p ∈ l).card := by
    refine (busy p (a i)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro l e
    obtain ⟨ea,m⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ea,p,i,m⟩,m⟩
  have b : A.card*S.card ≤ R * ∑ p ∈ A, (U.filter fun l => p ∈ l).card := by
    rw [mul_sum,←smul_eq_mul,←sum_const]
    exact sum_le_sum cost
  have eq : (∑ p ∈ A, (U.filter fun l => p ∈ l).card) =
      ∑ l ∈ U, (A.filter fun p => p ∈ l).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (p : ℝ²) (l : Line) => p ∈ l)
  rw [eq] at b
  refine b.trans (Nat.mul_le_mul_left _ ?_)
  change _ ≤ U.card*4
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fun l i => (card_le_card (filter_subset_filter _ a)).trans_eq
    (four_points (sub l (mem_filter.mp i).1))

theorem uniform_view (C R : ℕ) (cp : 0 < C) (rp : 0 < R) :
    ∃ N : ℕ, 0 < N ∧ ∀ {S X : Finset ℝ²} {T : Finset Line} {d : ℕ} {h : ℝ},
      N*(d+1) ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Good S h →
      (∀ l ∈ T, l ∈ four S) → Busy S T R → C*(visible S h X d).card < S.card := by
  obtain ⟨N,np,test⟩ := one_view (C*R*4) (by positivity)
  refine ⟨N,np,?_⟩
  intro S X T d h large cap u sub busy
  let A := visible S h X d
  let U := T.filter fun l => ∃ p ∈ A, p ∈ l
  have low : C*R*4*U.card < S.card^2 := by
    apply test (X := X) large cap u (fun _ i => sub _ (mem_filter.mp i).1)
    intro l i
    obtain ⟨p,a,pl⟩ := (mem_filter.mp i).2
    exact ⟨p,(mem_filter.mp a).1,pl,a⟩
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le S.card)
  rw [mul_assoc,← sq]
  refine (Nat.mul_le_mul_left _ (meetings (A := A) (filter_subset ..) sub busy)).trans_lt ?_
  convert! low using 1
  unfold U
  ring

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.meetings
#print axioms OrchardRoots.Vista.uniform_view
