import Expansion

/-!
# A dense family touching the known labels supplies linearly many new labels
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}


lemma busy_step (reg : Works L t D) (sz : t ≤ W.card)
    (cap : NonCollinearFor 5 (B : Set ℝ²)) (wb : W ⊆ B)
    (sup : supports B W V) (busy : Busy W V L)
    (y : Y ⊆ B) (touch : ∀ l ∈ V, touches Y l) :
    W ⊆ step D Y := by
  have live (l) (el : l ∈ V) : touches (Y ∩ W) l := by
    obtain ⟨p,h,u⟩ := touch l el
    exact ⟨p,mem_inter.mpr ⟨h,(sup _ el).2 p (y h) u⟩,u⟩
  intro p ep
  obtain ⟨A,_,_,_,_,a,v,h,_⟩ := reg sz (cap.subset wb)
    (fun l e => (sup _ e).1) busy inter_subset_right live
    (show 4*L*(∅ : Finset ℝ²).card ≤ W.card by simp) ep
  exact Gap.mem_step.mpr (Or.inr ((show Window.Listed D ((Y ∩ W) ∩ A) p from ⟨a,v,h⟩).mono
    (inter_subset_left.trans inter_subset_left)))

lemma hit_bill (sub : ∀ l ∈ V, l ∈ four B) (wb : W ⊆ B)
    (hits : ∀ l ∈ V, touches W l) : V.card ≤ W.card*B.card := by
  have a : V ⊆ W.biUnion (star V) := by
    intro l e
    obtain ⟨p,i,h⟩ := hits l e
    exact mem_biUnion.mpr ⟨p,i,mem_filter.mpr ⟨e,h⟩⟩
  refine (card_le_card a).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro p ep
  have g := pencil_bound sub (wb ep)
  change 3*(star V p).card ≤ B.card-1 at g
  omega

lemma step_gain (reg : Works L t D) (lp : 0 < L) (sz : L*t ≤ B.card)
    (ne : B.Nonempty) (cap : NonCollinearFor 5 (B : Set ℝ²))
    (sub : ∀ l ∈ N, l ∈ four B) (y : Y ⊆ B)
    (a : ∀ l ∈ N, touches Y l ∧ touches (B \ Y) l)
    (mass : 2*B.card^2 ≤ L*N.card) : B.card ≤ L*((B \ Y) ∩ step D Y).card := by
  obtain ⟨V,v,W,w,sup,busy,cost,large⟩ := dense_restriction sub L
  have bound : B.card^2 ≤ L*V.card := by omega
  have bp := card_pos.mpr ne
  have vp : V.Nonempty := by
    apply card_pos.mp
    by_contra! b
    rw [Nat.eq_zero_of_le_zero b,mul_zero] at bound
    exact (Nat.pow_pos bp (n := 2)).not_ge bound
  have tw := Nat.le_of_mul_le_mul_left (sz.trans (large vp)) lp
  have next := busy_step reg tw cap w sup busy y (fun l e => (a _ (v e)).1)
  have h (l) (el : l ∈ V) : touches ((B \ Y) ∩ step D Y) l := by
    obtain ⟨p,i,h⟩ := (a _ (v el)).2
    exact ⟨p,mem_inter.mpr ⟨i,next ((sup _ el).2 p (mem_sdiff.mp i).1 h)⟩,h⟩
  have c := hit_bill (fun l el => sub l (v el)) (inter_subset_left.trans sdiff_subset) h
  apply Nat.le_of_mul_le_mul_right _ bp
  rw [←sq,mul_assoc]
  exact bound.trans (Nat.mul_le_mul_left _ c)

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.busy_step
#print axioms OrchardRoots.Broad.hit_bill
#print axioms OrchardRoots.Broad.step_gain
