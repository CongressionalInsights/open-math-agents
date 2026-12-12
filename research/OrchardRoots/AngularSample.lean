import ManySeparated

/-!
# Recover all eight marks from a chosen fraction of the surrounding sample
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
variable {a₀ : Ray} {O Z : Finset Ray} {N : ℕ}
variable {D b I : ℕ}
variable {p' q' a' b' : ℝ²} {σ τ ι : ℝ} {r t₀ : ℕ}
  {e e' : ℝ² × ℝ²} {I₀ : Finset (ℝ² × ℝ²)}
open Zone (relative_value)

open OrchardRoots.Flow (neighbors view partners sight code Mix pool)

open OrchardRoots.Flow (Patch scaleCost cellCost)
open Broad (Piece Spans rounds run)
open Track (supports)
open Shift (Tests)
open Recover (length)
variable {W₀ : Finset ℝ²} {U₀ : Finset Line}

def Sample (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ)
    (y : Line → ℝ²) (d r H J M : ℕ) (D₀ : Tests (Fin (length M))) (l : Line) :=
  ∃ W ⊆ S, W.card ≤ H*d ∧
    ∃ G ⊆ partners S T h v y d (H*d) l, d^2 ≤ 2*H*G.card ∧
      supports S W (insert l G) ∧ (∀ k ∈ G, Spread S h v y l k r) ∧
      ∀ A ⊆ W, W.card ≤ J*A.card → W ⊆ run D₀ M A ∧
        (run D₀ M A).card ≤ (Gap.cost D₀)^[M] A.card

lemma sample {D₀ : Tests (Fin (length (rounds R J)))} (w : Spans R J n D₀)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (nd : n ≤ d)
    (g : Group S T h v y d r H R l) :
    Sample S T h v y d r H J (rounds R J) D₀ l := by
  obtain ⟨B,s,b,c,U,W,V,p,G,i,sz,sup,z⟩ := g
  have cp : NonCollinearFor 5 (B : Set ℝ²) := cap.subset (coe_subset.mpr s)
  exact ⟨W,p.subset.trans s,(card_le_card p.subset).trans c,G,i,sz,sup,z,
    fun A sub m => ⟨w p cp (nd.trans b) A sub m,Broad.run_cost _ _ le_rfl⟩⟩

/-- H and the separation ratio are fixed before the requested proportion.
Only the threshold and recovery procedure need to change with that proportion. -/
theorem angular_sample (C : ℕ) (cp : 0 < C) :
    ∃ H K : ℕ, 0 < H ∧ 0 < K ∧ ∀ J : ℕ, 0 < J →
      ∃ N M : ℕ, 0 < N ∧ ∃ D₀ : Tests (Fin (length M)),
        ∀ {S : Finset ℝ²} {T : Finset Line} {r d : ℕ}
          {v : Line → ℝ} {h : ℝ} {y : Line → ℝ²}, N ≤ d → H*d ≤ S.card →
          0 < r → K*r ≤ d →
          NonCollinearFor 5 (S : Set ℝ²) → Good S h →
          (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Marked S T y →
          C*(T.filter fun l => ¬ Sample S T h v y d r H J M D₀ l).card < S.card^2 := by
  obtain ⟨L,H,R,lp,hp,rp,e⟩ := many_separated C cp
  refine ⟨H,factor (2*C) (2*H),hp,by unfold factor;positivity,?_⟩
  intro J jp
  obtain ⟨n,np,F,z⟩ := Broad.spans R J rp jp
  refine ⟨L+n,rounds R J,by omega,F,?_⟩
  intro S T r d v h y dn big pos ds cap u sub o mark
  have b := e (by omega : L ≤ d) big pos ds cap u sub o mark
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans_lt b
  intro l el
  obtain ⟨i,j⟩ := mem_filter.mp el
  exact mem_filter.mpr ⟨i,fun g => j (sample z cap (by omega : n ≤ d) g)⟩

end
end OrchardRoots.Spacing

#print axioms OrchardRoots.Spacing.sample
#print axioms OrchardRoots.Spacing.angular_sample
