import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2
import Mathlib

/-! A same-color frequency criterion equivalent to the exact list-capture target in PR 68260. -/
namespace Erdos101CaptureEquivalence
open EuclideanGeometry
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2

/-- Delete all edges meeting a low-degree vertex, counting its edges once
against that vertex. The degrees in the conclusion refer to the input class. -/
theorem trim_class {V E : Type*} [DecidableEq E] (P : Finset V) (A : Finset E)
    (on : V → E → Prop) [DecidableRel on] (M n : ℕ) (hP : P.card ≤ n)
    (hA : 2*n^2 ≤ M*A.card) :
    ∃ F ⊆ A, n^2 ≤ M*F.card ∧
      ∀ e ∈ F, ∀ p ∈ P, on p e → n ≤ M*(A.filter (on p)).card := by
  classical
  let B := fun p => if M*(A.filter (on p)).card < n then A.filter (on p) else ∅
  have hB (p) : M*(B p).card ≤ n := by
    dsimp [B]
    split_ifs with h
    · exact h.le
    · simp
  have cost : M*(P.biUnion B).card ≤ n^2 := by
    calc
      _ ≤ M * ∑ p ∈ P, (B p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, n := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun p _ => hB p)
      _ ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_right n hP
  refine ⟨A \ P.biUnion B,Finset.sdiff_subset,?_,?_⟩
  · have h := Nat.mul_le_mul_left M (Finset.card_le_card_sdiff_add_card (s := A) (t := P.biUnion B))
    rw [Nat.mul_add] at h
    omega
  · intro e he p hp hpe
    obtain ⟨hmem,hnot⟩ := Finset.mem_sdiff.mp he
    by_contra! h
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨p,hp,by simpa [B,h] using Finset.mem_filter.mpr ⟨hmem,hpe⟩⟩

def Realizes (W : Finset ℝ²) (r : ℝ) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
    Function.Injective (fun i => q i 0) ∧
    (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0))

/-- The same problem inputs as H2. In the conclusion one label works on a
quadratic family, and every mark of every retained carrier has linear
frequency in the corresponding monochrome family A. -/
def Heavy : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K N : ℕ, ∀ U W : Finset ℝ²,
    N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ≤ W.card → ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
    (∀ f : ℝ² → ℝ, (f = (fun p => p 0) ∨ f = (fun p => p 1) ∨
      f = (fun p => p 0 + p 1) ∨ f = (fun p => p 1 - lam*p 0)) →
      ∃ B : Finset ℝ, δ * (U.card : ℝ) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card) →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    ∀ Lob : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ)^2 ≤ Lob.card →
    (∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0+p 1 ≠ q 0+q 1 ∧ p 1-lam*p 0 ≠ q 1-lam*q 0) →
    ∃ (r : ℝ) (A F : Finset (AffineSubspace ℝ ℝ²)), A ⊆ Lob ∧
      (∀ L ∈ A, Realizes W r L) ∧ F ⊆ A ∧ U.card^2 ≤ K*F.card ∧
      ∀ L ∈ F, ∀ p ∈ W, p ∈ L → U.card ≤ K*(A.filter (fun J => p ∈ J)).card

theorem capture_iff_heavy : H2 ↔ Heavy := by
  classical
  constructor
  · intro capture δ hδ
    obtain ⟨K,N,cap⟩ := capture δ hδ
    let C := (K*K+1)^2
    refine ⟨2*C,max 1 N,?_⟩
    intro U W hN hWU hnc hsize lam hl0 hl1 frame core Lob dense hL
    obtain ⟨R,P,F,hbudget,hmass,hclasses⟩ :=
      cap U W (by omega) hWU hnc hsize lam hl0 hl1 frame core Lob dense hL
    have witnesses (r : ℝ) (hr : r ∈ R) (L : AffineSubspace ℝ ℝ²) (h : L ∈ F r) :
        ∃ p ∈ P r, ∃ u ∈ P r, line[ℝ,p,u] = L := by
      obtain ⟨_,hsub,hdata⟩ := hclasses r hr
      obtain ⟨p,hp,u,hu,hne,hpL,huL⟩ := (hdata L h).1
      exact ⟨p,hp,u,hu,
        OMA.R_Erdos101_erdos_101_R7.line_through ((hL L (hsub h)).1) hpL huL hne⟩
    obtain ⟨r,hr,hmany⟩ := large_class (fun z : ℝ² × ℝ² => line[ℝ,z.1,z.2])
      R P F K U.card (by omega) hbudget hmass witnesses
    have hm : 2*U.card^2 ≤ (2*C)*(F r).card := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 hmany.le
    obtain ⟨G,hG,hcount,hfreq⟩ := trim_class W (F r) (fun p J => p ∈ J)
      (2*C) U.card (Finset.card_le_card hWU) hm
    obtain ⟨_,hsub,hdata⟩ := hclasses r hr
    exact ⟨r,F r,G,hsub,fun L h => (hdata L h).2,hG,hcount,hfreq⟩
  · intro heavy δ hδ
    obtain ⟨K,N,freq⟩ := heavy δ hδ
    refine ⟨max 1 K,N,?_⟩
    intro U W hN hWU hnc hsize lam hl0 hl1 frame core Lob dense hL
    obtain ⟨r,A,F,hA,hr,hF,hm,_⟩ := freq U W hN hWU hnc hsize lam hl0 hl1 frame core Lob dense hL
    refine ⟨{r}, fun _ => W, fun _ => F, ?_, ?_, ?_⟩
    · simp only [Finset.sum_singleton]
      exact (Finset.card_le_card hWU).trans (by
        simpa only [one_mul] using Nat.mul_le_mul_right U.card (le_max_left 1 K))
    · simpa only [Finset.sum_singleton] using hm.trans (Nat.mul_le_mul_right F.card (le_max_right 1 K))
    · intro r' hr'
      obtain rfl := Finset.mem_singleton.mp hr'
      refine ⟨Finset.Subset.rfl, hF.trans hA, ?_⟩
      intro L h
      obtain ⟨q,hq,hi,he⟩ := hr L (hF h)
      refine ⟨⟨q 0,(hq 0).1,q 1,(hq 1).1,?_,(hq 0).2,(hq 1).2⟩, q,hq,hi,he⟩
      intro hh
      exact (by decide : (0 : Fin 4) ≠ 1) (hi (congrArg (fun p : ℝ² => p 0) hh))

#print axioms capture_iff_heavy
end Erdos101CaptureEquivalence
