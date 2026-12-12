import Containment

/-!
# Two independent scales for mixed joins of the original lines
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

def Cross (S : Finset ℝ²) (h : ℝ) (d H L : ℕ) (l k : Line) :=
  ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ k → Local S h d H L p q

def failed (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v₀ : Line → ℝ) (y : Line → ℝ²)
    (D d H L : ℕ) :=
  (neighbors S T h v₀ y D).filter fun i => ¬ Cross S h d H L i.1 i.2

lemma fail_sub (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v₀ : Line → ℝ) (y : Line → ℝ²)
    (D d H L : ℕ) :
    failed S T h v₀ y D d H L ⊆
      affected S T h v₀ y D (fun p => {p}) ∪
      affected S T h v₀ y D (rows S (strays S h d H (L*d))) := by
  intro i e
  obtain ⟨m,g⟩ := mem_filter.mp e
  by_contra no
  apply g
  intro p ep a q eq b
  refine outside ep eq ?_ ?_
  · rintro rfl
    exact no (mem_union_left _ (mem_filter.mpr ⟨m,p,ep,a,p,mem_singleton_self _,b⟩))
  intro c
  exact no (mem_union_right _ (mem_filter.mpr
    ⟨m,p,ep,a,q,mem_filter.mpr ⟨eq,c⟩,b⟩))

/-- D bounds the original distance between the two lines. The observation
width d is arbitrary and need not be related to D. -/
theorem all_observations (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, 0 < N ∧ ∀ H : ℕ, 0 < H → ∃ L : ℕ, 0 < L ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {D d : ℕ}
        {v₀ : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, N ≤ S.card → N ≤ D → 0 < d →
        NonCollinearFor 5 (S : Set ℝ²) → Good S h → (∀ l ∈ T, l ∈ four S) →
        Ordered S T h v₀ → Marked S T y →
        C*(failed S T h v₀ y D d H L).card < S.card^2*D^2 := by
  obtain ⟨N,np,w⟩ := Flow.few_linked (2*C) (by positivity)
  refine ⟨N,np,?_⟩
  intro H hp
  refine ⟨rangeCost N H,by unfold rangeCost;positivity,?_⟩
  intro S T D d v₀ h y ns nd dp cap g sub o mark
  have a := w ns nd cap g sub o mark (E := fun p => {p})
    (fun p i => singleton_subset_iff.mpr i) (by simpa [Zone.budget,sq] using
      (Nat.mul_le_mul_right S.card ns))
  have b := w ns nd cap g sub o mark (E := rows S (strays S h d H (rangeCost N H*d)))
    (fun _ _ => filter_subset ..) ((Nat.mul_le_mul_left _ (rows_count ..)).trans
      (strays_bound g cap dp hp N))
  have e := (card_le_card (fail_sub S T h v₀ y D d H (rangeCost N H))).trans (card_union_le ..)
  have t := Nat.mul_le_mul_left C e
  rw [mul_add] at t
  rw [mul_assoc 2] at a b
  omega

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.fail_sub
#print axioms OrchardRoots.Glass.all_observations
