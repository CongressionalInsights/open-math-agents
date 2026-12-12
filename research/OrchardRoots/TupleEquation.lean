import LiftMotions
import PinDegrees

/-!
# A single rational equation for every ordered selection in every bounded sample
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

open MvPolynomial

variable {I J : Type}

lemma fixed_equation [Finite I] [Finite J] (l : J → I) (c : J → Bool) :
    ∃ F : MvPolynomial J ℚ, F ≠ 0 ∧ ∀ x : I → Vector2,
      ¬Free x l c → aeval (choice x l c) F = 0 := by
  by_contra! h
  obtain ⟨x,no,ind⟩ := independent_lift (fun x => choice x l c)
    (fun x => ¬Free x l c) h
  obtain ⟨s,yes⟩ := limit_free x l c ind
  exact no s yes

theorem tuple_equation (J : Type) [Fintype J] (M : ℕ) :
    ∃ F : MvPolynomial J ℚ, F ≠ 0 ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ M →
      ∀ (x : I → Vector2) (l : J → I) (c : J → Bool),
        ¬Free x l c → aeval (choice x l c) F = 0 := by
  let E := (J → Fin M) × (J → Bool)
  choose F nz good using fun a : E => fixed_equation a.1 a.2
  refine ⟨∏ a, F a, prod_ne_zero_iff.mpr (fun a _ => nz a),?_⟩
  intro I _ n x l c bad
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (n.trans_eq (Fintype.card_fin M).symm)
  let y : Fin M → Vector2 := Function.extend i x 0
  have eq : y ∘ i = x := funext (fun a => i.injective.extend_apply x 0 a)
  have ne : ¬Free y (i ∘ l) c := by
    intro h
    have g := h.restrict i l (fun _ => rfl)
    rw [eq] at g
    exact bad g
  rw [map_prod]
  refine prod_eq_zero (mem_univ ((i ∘ l,c) : E)) ?_
  have e : choice y (i ∘ l) c = choice x l c := by
    change choice (y ∘ i) l c = _
    rw [eq]
  rw [←e]
  exact good (i ∘ l,c) y ne

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

theorem core_equation (J : Type) [Fintype J] (M C : ℕ) (many : 624*C < Fintype.card J) :
    ∃ F : MvPolynomial J ℚ, F ≠ 0 ∧
      ∀ {B S : Finset ℝ²} {T U : Finset Line} {L : Line} {m : ℕ},
        Core S T C m L B U → m ≤ M → 2*C ≤ m → 0 < m →
        ∀ l : J → B, ∀ c : J → Bool, aeval (choice (points B) l c) F = 0 := by
  obtain ⟨F,nz,h⟩ := tuple_equation J (13*M)
  refine ⟨F,nz,?_⟩
  intro B S T U L m b e cm mp l c
  exact h B (by rw [Fintype.card_coe];exact b.size.trans (Nat.mul_le_mul_left _ e)) _
    l c (fun yes => many.not_ge (core_free_bound b cm mp yes))

theorem all_samples (J : Type) [Fintype J] (M : ℕ) :
    ∃ F : MvPolynomial J ℚ, F ≠ 0 ∧
      ∀ {B : Finset ℝ²} {U : Finset Line} {d : ℕ},
        B.card ≤ M → (∀ L ∈ U, L ∈ four B) → 2 ≤ d →
        (∀ p ∈ B, d ≤ (U.filter fun l => p ∈ l).card) →
        48*B.card < d*Fintype.card J →
        ∀ l : J → B, ∀ c : J → Bool, aeval (choice (points B) l c) F = 0 := by
  obtain ⟨F,nz,h⟩ := tuple_equation J M
  refine ⟨F,nz,?_⟩
  intro B U d size sub dp deg big l c
  exact h B (by rwa [Fintype.card_coe]) _ l c
    (fun yes => big.not_ge (free_bound sub dp deg yes))

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.tuple_equation
#print axioms OrchardRoots.Balance.core_equation
#print axioms OrchardRoots.Balance.all_samples
