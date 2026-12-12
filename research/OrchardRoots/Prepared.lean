import JoinTests
import SpanSelection

/-!
# A bounded number of fixed columns suffices for the motion test

Every selected column is an actual neighbor of all retained rows.
Padding by zero lists imposes no constraint.
-/

namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

variable {I ι J : Type}

def prepared (x z : I → ι → P) (anchors : J → ι → P) (a : I) : Prop :=
  (∀ b, perspective (x a) (anchors b)) ∧
  ∀ u, (∀ b, admissible (x a) (anchors b) u) → admissible (x a) (z a) u

lemma pad {X : Type} [Zero X] {m : ℕ} (B : Finset X) (le : B.card ≤ m) :
    ∃ g : Fin m → X, (∀ b ∈ B, ∃ i, g i = b) ∧ ∀ i, g i ∈ B ∨ g i = 0 := by
  obtain ⟨e⟩ : Nonempty (↥B ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using le)
  let g := Function.extend e (fun a : ↥B => a.val) (fun _ => (0:X))
  have h (v : ↥B) : g (e v) = v.val := e.injective.extend_apply _ _ _
  refine ⟨g,fun b hb => ⟨e ⟨b,hb⟩,h ⟨b,hb⟩⟩,?_⟩
  intro i
  by_cases v : ∃ a, e a = i
  · obtain ⟨a,rfl⟩ := v
    exact Or.inl ((h a).symm ▸ a.property)
  exact Or.inr (Function.extend_apply' _ _ _ v)

lemma zero_column (x : ι → P) : perspective x 0 := by
  intro i j h
  simp [trio,wedge]

theorem prepare (ι : Type) [Finite ι] :
    ∃ m : ℕ, ∀ {I : Type} {S : Finset I} {n C : ℕ}, 0 < n →
      ∀ (x z : I → ι → P), n^2 ≤ C*S.card →
        (S.image x).card ≤ n → (S.image z).card ≤ n →
        (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
        (∀ u ∈ S, perspective (x u) (z u)) →
        ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
          ∃ anchors : Fin m → ι → P, ∀ a ∈ T, prepared x z anchors a := by
  obtain ⟨W,hW,hw⟩ := limited_tests ι
  have := Module.Finite.of_fg hW
  refine ⟨Module.finrank ℝ W,?_⟩
  intro I S n C hn x z dense xn zn pair persp
  obtain ⟨B,bm,T,ts,dT,prop⟩ :=
    select_generators hn x z tests W hw perspective dense xn zn pair persp
  obtain ⟨g,hg,hg'⟩ := pad B bm
  refine ⟨T,ts,dT,g,?_⟩
  intro a ha
  obtain ⟨sp,adj⟩ := prop a ha
  constructor
  · intro b
    rcases hg' b with h|h
    · exact adj _ h
    rw [h]
    exact zero_column _
  intro u good
  apply test_span (T := (B : Set (ι → P))) sp
  intro b hb
  obtain ⟨i,rfl⟩ := hg b hb
  exact good i

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.prepare
