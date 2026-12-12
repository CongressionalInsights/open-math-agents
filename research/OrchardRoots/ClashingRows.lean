import SeparatedJoins

/-!
# Uniformly few original lines have many close pairs of joins
-/

namespace OrchardRoots.Spacing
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
variable {p' q' a' b' : ℝ²} {σ τ ι : ℝ} {r t₀ : ℕ}
  {e e' : ℝ² × ℝ²} {I₀ : Finset (ℝ² × ℝ²)}
open Zone (relative_value)

open OrchardRoots.Flow (neighbors view partners sight code Mix pool)


def losses (T : Finset Line) (G : Finset (Line × Line)) (K d : ℕ) :=
  T.filter fun l => d^2 ≤ K*(T.filter fun k => (l,k) ∈ G).card

lemma row_budget (T : Finset Line) (G : Finset (Line × Line)) (K d : ℕ) :
    (losses T G K d).card*d^2 ≤ K*G.card := by
  let L := losses T G K d
  let A := fun l => (T.filter fun k => (l,k) ∈ G).card
  have b : L.card*d^2 ≤ K*∑ l ∈ L, A l := by
    rw [←smul_eq_mul,←sum_const,mul_sum]
    exact sum_le_sum fun _ i => (mem_filter.mp i).2
  have e : ∑ l ∈ L, A l = ((L ×ˢ T).filter fun p => p ∈ G).card := by
    unfold A
    rw [card_filter _ (L ×ˢ T),sum_product]
    exact sum_congr rfl fun l _ => card_filter ..
  rw [e] at b
  exact b.trans (Nat.mul_le_mul_left _ (card_le_card fun _ i => (mem_filter.mp i).2))

def factor (C K : ℕ) := C*K*560160

lemma few_losses (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (o : Ordered S T h v) (mark : Marked S T y) (sub : ∀ l ∈ T, l ∈ four S)
    (cp : 0 < C) (kp : 0 < K) (rp : 0 < r) (ds : factor C K*r ≤ d) :
    C*(losses T (alerts S T h v y d r) K d).card ≤ S.card^2 := by
  have le : r ≤ d := (Nat.le_mul_of_pos_left _ (show 0 < factor C K by
    unfold factor;positivity)).trans ds
  have dp := rp.trans_le le
  let G := alerts S T h v y d r
  let V := losses T G K d
  have sz := alerts_size u cap o mark sub le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d^2 by positivity)
  change C*V.card*d^2 ≤ S.card^2*d^2
  rw [mul_assoc]
  calc
    _ ≤ C*(K*G.card) := Nat.mul_le_mul_left _ (row_budget T G K d)
    _ ≤ C*(K*(140040*S.card^2*(2*r)*(2*d))) := by
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sz.trans ?_))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = S.card^2*(factor C K*r*d) := by unfold factor;ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [sq];exact Nat.mul_le_mul_right _ ds)

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.row_budget
#print axioms OrchardRoots.Spacing.few_losses
