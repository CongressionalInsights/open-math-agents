import EventBudget
import BlockMoments

/-!
# Many close pairs of original lines at every scale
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

lemma enough (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (mark : Marked S T y) (mp : 0 < m) (ma : m ≤ S.card) (md : 26*m ≤ d)
    (v : Line → ℝ) :
    (T.card*m)^2 ≤ 4100000*S.card*S.card*(neighbors S T h v y d).card := by
  let f := relative h 1 0
  have near (l) (_ : l ∈ T) : Band.Near f S S.card (v l) (y l) := by
    refine ⟨0,?_⟩
    unfold Belt.dist
    rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..]
    apply card_le_card
    intro q eq
    rcases mem_symmDiff.mp eq with ⟨a,_⟩|⟨a,_⟩ <;> exact (mem_filter.mp a).1
  refine Band.zone_moment (Zone.relative_inj u one_ne_zero 0) (Zone.relative_cap cap one_ne_zero 0 h)
    mp ma ma (fun l i => (mark l i).1) near _ ?_
  intro l el j ej le
  rw [Broad.same_sign,Broad.same_sign] at le
  exact mem_filter.mpr ⟨mem_product.mpr ⟨el,ej⟩,le.trans md⟩

def scaleCost (C : ℕ) := C^2*52^2*4100000

theorem near_density (u : Good S h) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (mark : Marked S T y) (dense : S.card^2 ≤ C*T.card)
    (dp : 26 ≤ d) (ds : d ≤ S.card) (v : Line → ℝ) :
    S.card^2*d^2 ≤ scaleCost C*(neighbors S T h v y d).card := by
  let m := d / 26
  have p : 0 < m := Nat.div_pos dp (by decide)
  have h₁ : m ≤ S.card := (Nat.div_le_self ..).trans ds
  have h₂ : 26*m ≤ d := Nat.mul_div_le ..
  have h₃ : d ≤ 52*m := by
    have z : d < 26*(m+1) := Nat.lt_mul_div_succ _ (by decide)
    omega
  have e := enough u cap mark p h₁ h₂ v
  have n := p.trans_le h₁
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.card^2 by positivity)
  calc
    _ = (S.card^2*d)^2 := by ring
    _ ≤ (C*T.card*(52*m))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul dense h₃) _
    _ = (C*52)^2*(T.card*m)^2 := by ring
    _ ≤ (C*52)^2*(4100000*S.card*S.card*(neighbors S T h v y d).card) :=
      Nat.mul_le_mul_left _ e
    _ = _ := by unfold scaleCost;ring

end
end OrchardRoots.Flow

#print axioms OrchardRoots.Flow.enough
#print axioms OrchardRoots.Flow.near_density
