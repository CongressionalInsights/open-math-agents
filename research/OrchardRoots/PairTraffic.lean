import EventBudget

/-!
# The total multiplicity of pairs of marks over pairs of physical lines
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


def weight (P : Finset (Line × Line)) (a q : ℝ²) :=
  (P.filter fun w => a ∈ w.1 ∧ q ∈ w.2).card

def heavy (S : Finset ℝ²) (P : Finset (Line × Line)) (H d : ℕ) (a : ℝ²) :=
  S.filter fun q => H*d^2 < weight P a q

lemma total_weight (sub : ∀ l ∈ T, l ∈ four S) (pt : P ⊆ T ×ˢ T) :
    (∑ a ∈ S, ∑ q ∈ S, weight P a q) ≤ 16*P.card := by
  let R := fun (e : ℝ² × ℝ²) (w : Line × Line) => e.1 ∈ w.1 ∧ e.2 ∈ w.2
  have rev : ∑ i ∈ S ×ˢ S, weight P i.1 i.2 =
      ∑ w ∈ P, ((S ×ˢ S).filter fun e => R e w).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have one (w) (e : w ∈ P) : ((S ×ˢ S).filter fun i => R i w).card ≤ 16 := by
    obtain ⟨a,b⟩ := mem_product.mp (pt e)
    have inc : ((S ×ˢ S).filter fun i => R i w) ⊆
        (S.filter fun q => q ∈ w.1) ×ˢ (S.filter fun q => q ∈ w.2) := by
      intro i j
      obtain ⟨k,s,t⟩ := mem_filter.mp j
      obtain ⟨x,z⟩ := mem_product.mp k
      exact mem_product.mpr ⟨mem_filter.mpr ⟨x,s⟩,mem_filter.mpr ⟨z,t⟩⟩
    refine (card_le_card inc).trans ?_
    rw [card_product,four_points (sub _ a),four_points (sub _ b)]
  rw [sum_product] at rev
  refine rev.le.trans ((sum_le_sum one).trans_eq ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

lemma heavy_bound (sub : ∀ l ∈ T, l ∈ four S) (pt : P ⊆ T ×ˢ T)
    (b : P.card ≤ L*(S.card^2*d^2)) (dp : 0 < d) (J : ℕ) :
    J*budget (heavy S P (J*16*L) d) S ≤ S.card^2 := by
  let H := J*16*L
  have one (a) (_ : a ∈ S) : H*d^2*(heavy S P H d a).card ≤ ∑ q ∈ S, weight P a q := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    refine le_trans (sum_le_sum (fun q i => (mem_filter.mp i).2.le)) ?_
    exact sum_le_sum_of_subset (filter_subset ..)
  have all := (sum_le_sum one).trans ((total_weight sub pt).trans (Nat.mul_le_mul_left 16 b))
  rw [←mul_sum] at all
  by_cases l : L = 0
  · have q := Nat.eq_zero_of_le_zero (b.trans (by simp [l]))
    have hp (a) : heavy S P H d a = ∅ := by
      simp [heavy,weight,card_eq_zero.mp q]
    change J*budget (heavy S P H d) S ≤ _
    simp [Zone.budget,hp]
  have lp : 0 < L := Nat.pos_of_ne_zero l
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*L*d^2 by positivity)
  change 16*L*d^2*(J*budget (heavy S P H d) S) ≤ _
  calc
    _ = H*d^2*budget (heavy S P H d) S := by unfold H;ring
    _ ≤ 16*(L*(S.card^2*d^2)) := all
    _ = _ := by ring

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.total_weight
#print axioms OrchardRoots.Flow.heavy_bound
