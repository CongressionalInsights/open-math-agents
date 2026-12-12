import FullDiagram

/-!
# Uniformly many complete quadrangles with no accidental collinearity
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
variable {i' j' k' j₁ i₁ k₁ i₂ j₂ : Fin 4} {p' q' z : ℝ²} {β : ℕ}
variable {Ξ : ℝ² → ℝ² → ℝ² → Finset ℝ²}

lemma four_roles (sub : ∀ l ∈ T, l ∈ four S) : ∃ f, Roles S T f := by
  have c (l) (i : l ∈ T) :
      ∃ f : Fin 4 → ℝ², Function.Injective f ∧ ∀ b, f b ∈ S ∧ f b ∈ l := by
    let B := hitsOf S l
    let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥B = 4 by
      rw [Fintype.card_coe];exact four_points (sub _ i))).symm
    exact ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective,
      fun j => mem_filter.mp (e j).property⟩
  choose! f g z using c
  exact ⟨f,sub,z,g⟩

lemma budget_both (cap : NonCollinearFor 5 (S : Set ℝ²))
    (size : 2*K*bound3 ≤ d) (x : ∀ p q z, 2*K*(Λ p q z).card ≤ d)
    (p q z : ℝ²) : K*(both S Λ p q z).card ≤ d := by
  have y := x p q z
  refine (Nat.mul_le_mul_left _ ((card_union_le ..).trans
    (Nat.add_le_add_left (extend3_size cap p q z) _))).trans ?_
  rw [mul_add]
  rw [mul_assoc 2] at y size
  omega

/-- Each healthy center has a single common witnessing family. Every one of
its listed partners gives six original four-point lines and no further line
containing three of their sixteen sample points. -/
theorem diagrams (C : ℕ) (cp : 0 < C) :
    ∃ H L Q R I : ℕ, 0 < H ∧ 0 < L ∧ 0 < Q ∧ 0 < R ∧ 0 < I ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D : Tests (Fin (length M)),
      ∀ {S : Finset ℝ²} {T : Finset Line} {d r w : ℕ}
        {h : ℝ} {v : Line → ℝ} {y : Line → ℝ²} {f : Line → Fin 4 → ℝ²}
        {P : Finset (ℝ² × ℝ²)} {Λ : ℝ² → ℝ² → ℝ² → Finset ℝ²},
         N ≤ d → H*d ≤ S.card → 0 < w → 0 < r → Q*r ≤ d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → Roles S T f →
        Ordered S T h v → Marked S T y → Q*P.card ≤ S.card^2 →
        (∀ p q z, I*(Λ p q z).card ≤ d) →
        C*(T.filter fun l => ¬ DiagramCenter S T f h v y d H L J M D r w R P Λ l).card < S.card^2 := by
  obtain ⟨H,L,Q,R,K,hp,lp,qp,rp,kp,b⟩ := selected_frames C cp
  refine ⟨H,L,Q,R,2*K,hp,lp,qp,rp,by omega,?_⟩
  intro J jp
  obtain ⟨N,M,np,D,z⟩ := b J jp
  refine ⟨N+2*K*bound3,M,by omega,D,?_⟩
  intro S T d r w h v y f P Λ dn sn wp pr lo cap g roles ord mk p a
  have i := budget_both cap (by omega : 2*K*bound3 ≤ d) a
  have m := z (by omega : N ≤ d) sn wp pr lo cap g roles ord mk p i
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card ?_)) m
  intro l k
  obtain ⟨j,no⟩ := mem_filter.mp k
  exact mem_filter.mpr ⟨j,fun x => no (diagram_center roles x)⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.four_roles
#print axioms OrchardRoots.Frame.budget_both
#print axioms OrchardRoots.Frame.diagrams
