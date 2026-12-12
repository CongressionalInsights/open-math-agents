import EscapeRules

/-!
# A single finite collection for every labeling of bounded size
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Motion Balance Freeze

variable {A J I : Type} {w : Ultrafilter A}

def AllRules (D : Tests J) (M : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ M → ∀ x : I → P, ∀ y : J → ℝ,
    ∀ R : Avoid I, ∃ z, Moves D x y R z

theorem all_rules (J : Type) [Finite J] (M : ℕ) : ∃ D : Tests J, AllRules D M := by
  obtain ⟨D,h⟩ := escape_rules (Fin M) J
  refine ⟨D,?_⟩
  intro I _ n x y R
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin M) by simpa)
  let t : Fin M → P := Function.extend f x 0
  let Q : Avoid (Fin M) := Function.extend f R 0
  have eq : t ∘ f = x := funext (fun _ => f.injective.extend_apply x 0 _)
  have qe : Q ∘ f = R := funext (fun _ => f.injective.extend_apply R 0 _)
  obtain ⟨z,sh,fix,avoid⟩ := h t y Q
  rw [←eq,←qe]
  refine ⟨z ∘ f,⟨fun i j => sh.same (f i) (f j),fun i j k => sh.col (f i) (f j) (f k)⟩,?_,
    fun i b => avoid (f i) b⟩
  intro i b lock
  refine fix _ _ ?_
  exact fun u p g => lock (u ∘ f) (fun a c d => p (f a) (f c) (f d)) (fun a => g (f a))

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.all_rules
