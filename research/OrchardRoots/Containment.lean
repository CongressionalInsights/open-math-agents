import Straying
import AngularSample

/-!
# Uniform control over all possible observed neighborhoods for almost all joins
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}
open OrchardRoots.Flow (neighbors code sight pool view affected)
open History (Marked Ordered)
variable {T U : Finset Line} {l k : Line} {y : Line → ℝ²} {v₀ : Line → ℝ}
  {E : ℝ² → Finset ℝ²} {i : Line × Line} {r₀ : ℕ}

def Local (S : Finset ℝ²) (h : ℝ) (d H L : ℕ) (p q : ℝ²) :=
  p ≠ q ∧ ∀ X ⊆ S, compact S h d H X → p ∈ visible S h X d → q ∈ visible S h X d →
    dist X (join S h p q) ≤ L*d

lemma outside (a : p ∈ S) (b : q ∈ S) (n : p ≠ q)
    (z : (p,q) ∉ strays S h d H (L*d)) : Local S h d H L p q := by
  refine ⟨n,?_⟩
  intro X sub c i j
  exact le_of_not_gt fun e => z (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,n,X,sub,c,i,j,e⟩)

def rangeCost (C H : ℕ) := (4514080*C+4)^3*H^2

lemma strays_bound (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (dp : 0 < d) (hp : 0 < H) (C : ℕ) :
    C*(strays S h d H (rangeCost C H*d)).card ≤ S.card^2 := by
  let j := 4514080*C+4
  have x := strays_size g cap dp hp (show 4 ≤ j by omega)
  rw [show rangeCost C H*d = radius j d H by unfold rangeCost radius j;ring]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4514080)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 4514080*C ≤ j by omega)).trans x

theorem original_joins (g : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (sub : ∀ l ∈ T, l ∈ four S) (dp : 0 < d) (hp : 0 < H) (C : ℕ) :
    C*(T.filter fun l => ∃ p ∈ S, p ∈ l ∧ ∃ q ∈ S, q ∈ l ∧ p ≠ q ∧
      ¬ Local S h d H (rangeCost C H) p q).card ≤ S.card^2 := by
  let B := strays S h d H (rangeCost C H*d)
  let f := fun z : ℝ² × ℝ² => line[ℝ,z.1,z.2]
  refine le_trans (Nat.mul_le_mul_left C ((card_le_card ?_).trans
    (show (B.image f).card ≤ B.card from card_image_le))) (strays_bound g cap dp hp C)
  intro l i
  obtain ⟨k,p,a,pl,q,b,ql,n,r⟩ := mem_filter.mp i
  exact mem_image.mpr ⟨(p,q),Classical.byContradiction fun e => r (outside a b n e),
    line_through (sub l k) pl ql n⟩

def rows (S : Finset ℝ²) (P : Finset (ℝ² × ℝ²)) (p : ℝ²) :=
  S.filter fun q => (p,q) ∈ P

lemma rows_count (S : Finset ℝ²) (P : Finset (ℝ² × ℝ²)) :
    Zone.budget (rows S P) S ≤ P.card := by
  have h : Zone.budget (rows S P) S = ((S ×ˢ S).filter fun z => z ∈ P).card := by
    unfold Zone.budget rows
    rw [card_filter _ (S ×ˢ S),sum_product]
    exact sum_congr rfl fun _ _ => card_filter ..
  rw [h]
  exact card_le_card fun _ e => (mem_filter.mp e).2

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.outside
#print axioms OrchardRoots.Glass.strays_bound
#print axioms OrchardRoots.Glass.original_joins
#print axioms OrchardRoots.Glass.rows_count
