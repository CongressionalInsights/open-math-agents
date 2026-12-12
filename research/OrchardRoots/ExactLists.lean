import PropagateImages

/-!
# Six possible locations for every label in a sample of large minimum degree
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}
variable {g' : ℝ² → ℝ²} {L' : Sweep.Line → Sweep.Line} {p a b : ℝ²} {C : ℕ}

lemma six_bound {X : Type} {W : Set X}
    (no : ∀ f : Fin 7 → X, (∀ i, f i ∈ W) → ¬Function.Injective f) :
    ∃ D : Finset X, D.card ≤ 6 ∧ ∀ x ∈ W, x ∈ D := by
  have h (D : Finset X) (sub : ↑D ⊆ W) : D.card ≤ 6 := by
    by_contra! e
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 7) ≤ Fintype.card ↥D by simp only [Fintype.card_fin,Fintype.card_coe]; omega)
    exact no (fun i => f i) (fun _ => sub (f _).property)
      (Subtype.val_injective.comp f.injective)
  by_cases fin : W.Finite
  · exact ⟨fin.toFinset,h _ (by simp),by simp⟩
  obtain ⟨D,s,e⟩ := Set.Infinite.exists_subset_card_eq fin 7
  exact ((h D s).not_gt (by omega)).elim

lemma never_seven (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {q : Sweep.Line → ℝ²}
      {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line},
      N ≤ S.card → (∀ l ∈ T, l ∈ four S) → History.Marked S T q → Busy S T C →
      (∀ i, Placement S T q (f i) (w i)) →
      ∀ p ∈ S, ¬Function.Injective (fun i => f i p) := by
  obtain ⟨N,few⟩ := seven_flags (2*C*C) (by positivity)
  refine ⟨max N (98*C),?_⟩
  intro S T q f w big sub piv busy h p hp sep
  obtain ⟨n,low⟩ := max_le_iff.mp big
  have stars := (busy p hp).trans (Nat.mul_le_mul_left _ (propagate sub piv h hp sep))
  have lb : S.card ≤ 2*C*(splitLabels S f).card := by nlinarith only [stars,low]
  apply (few n sub piv h).not_ge
  calc
    S.card^2 ≤ (2*C*(splitLabels S f).card)*S.card := by
      rw [sq]
      exact Nat.mul_le_mul_right _ lb
    _ ≤ 2*C*C*((flags S T).filter (seven f)).card := by
      rw [mul_assoc (2*C),mul_assoc (2*C)]
      exact Nat.mul_le_mul_left _ (split_cost busy f)

/-- No exceptional lines or labels. Every allowed image of each original
point belongs to its one fixed list of size at most six. -/
theorem exact_lists (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {q : Sweep.Line → ℝ²},
      N ≤ S.card → (∀ l ∈ T, l ∈ four S) → History.Marked S T q → Busy S T C →
      ∃ R : ℝ² → Finset ℝ², (∀ p, (R p).card ≤ 6) ∧
        ∀ (g : ℝ² → ℝ²) (L : Sweep.Line → Sweep.Line), Placement S T q g L →
          ∀ p ∈ S, g p ∈ R p := by
  obtain ⟨N,no⟩ := never_seven C cp
  refine ⟨N,?_⟩
  intro S T q n sub piv busy
  let W (p : ℝ²) := {x | p ∈ S ∧ ∃ g L, Placement S T q g L ∧ g p = x}
  have each (p : ℝ²) : ∃ D : Finset ℝ², D.card ≤ 6 ∧ ∀ x ∈ W p, x ∈ D := by
    apply six_bound
    intro a h inj
    choose f w place eq using fun i => (h i).2
    exact no n sub piv busy place p (h 0).1 (by simpa only [eq] using inj)
  choose R size all using each
  exact ⟨R,size,fun g L h p hp => all p _ ⟨hp,g,L,h,rfl⟩⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.exact_lists
