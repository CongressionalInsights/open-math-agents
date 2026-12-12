import LocalTransversals

/-!
# Require every fourth vertex to escape any short list made from the other three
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

lemma choose_after (ord : Ordered S T h v) (m : Marked S T y)
    (w' : Wealth S T f h v y d H L J M D r w R P l)
    (b : 2*L*(costs S T f h v y d (veto Λ) l).card < d^2) :
    Choice S T f h v y d H (2*L) J M D r w R P Λ l := by
  obtain ⟨G,W,loc,x,i,a⟩ := w'
  let B := costs S T f h v y d (veto Λ) l
  let U := G.filter fun k => Selected S G f h v y d r w R P Λ (l,k)
  have e : (G.filter fun k => Full S G f h v y d r w R P (l,k)) ⊆ U ∪ B := by
    intro k j
    obtain ⟨kg,y'⟩ := mem_filter.mp j
    by_cases c : veto Λ (marks S G f (l,k)) (read f (l,k))
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨loc.1 kg,loc.2.2.2.2 l i k kg⟩,
        veto_increases S Λ (watches ord m loc i) (filter_subset ..) _ c⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨kg,y',c⟩)
  have t := a.trans (Nat.mul_le_mul_left L ((card_le_card e).trans (card_union_le ..)))
  refine ⟨G,W,loc,x,i,?_⟩
  change d^2 ≤ 2*L*U.card
  change 2*L*B.card < d^2 at b
  rw [mul_assoc 2] at b ⊢
  rw [mul_add] at t
  omega

theorem selected_frames (C : ℕ) (cp : 0 < C) :
    ∃ H L Q R I : ℕ, 0 < H ∧ 0 < L ∧ 0 < Q ∧ 0 < R ∧ 0 < I ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D : Tests (Fin (length M)),
      ∀ {S : Finset ℝ²} {T : Finset Line} {d r w : ℕ}
        {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {P : Finset (ℝ² × ℝ²)} {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²},
         N ≤ d → H*d ≤ S.card → 0 < w → 0 < r → Q*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
        Ordered S T h v → Marked S T y → Q*P.card ≤ S.card^2 →
        (∀ p q z, I*(Λ p q z).card ≤ d) →
        C*(T.filter fun l => ¬ Choice S T f h v y d H L J M D r w R P Λ l).card < S.card^2 := by
  obtain ⟨H,L,Q,R,hp,lp,qp,rp,z⟩ := full_frames (2*C) (by positivity)
  obtain ⟨M₀,I,_,ip,x⟩ := rare_vetoes (2*C) (2*L) (by positivity) (by positivity)
  refine ⟨H,2*L,Q,R,I,hp,by omega,qp,rp,ip,?_⟩
  intro J jp
  obtain ⟨N,M,np,D,b⟩ := z J jp
  refine ⟨N+M₀,M,by omega,D,?_⟩
  intro S T d r w h v y f P Λ dn sn wp pr lo cap g roles ord mk p a
  have t := b (by omega : N ≤ d) sn wp pr lo cap g roles ord mk p
  have c := x (by omega : M₀ ≤ d) ((Nat.le_mul_of_pos_left _ hp).trans sn) cap g roles ord mk a
  let A := T.filter fun l => ¬ Wealth S T f h v y d H L J M D r w R P l
  let B := T.filter fun l => d^2 ≤ 2*L*(costs S T f h v y d (veto Λ) l).card
  have e : (T.filter fun l => ¬ Choice S T f h v y d H (2*L) J M D r w R P Λ l) ⊆ A ∪ B := by
    intro l i
    obtain ⟨lt,k⟩ := mem_filter.mp i
    by_cases y' : Wealth S T f h v y d H L J M D r w R P l
    · exact mem_union_right _ (mem_filter.mpr ⟨lt,le_of_not_gt (fun q =>
        k (choose_after ord mk y' q))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨lt,y'⟩)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C ((card_le_card e).trans (card_union_le ..))) ?_
  change 2*C*A.card < S.card^2 at t
  change 2*C*B.card < S.card^2 at c
  rw [mul_assoc 2] at t c
  rw [mul_add]
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.choose_after
#print axioms OrchardRoots.Frame.selected_frames
