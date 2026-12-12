import ExactLists
import FewUnlisted

/-!
# The pivot coordinates alone list every point of a sufficiently large dense core
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Motion Balance Freeze OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y : Finset ℝ²} {T U : Finset Sweep.Line} {l : Sweep.Line}
  {q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {z : Coord B ℝ}
  {m C M r : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ}

/-- The scale threshold does not depend on the maximum size used for the tests. -/
theorem complete_list (C : ℕ) (cp : 0 < C) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ {S B Y : Finset ℝ²} {U T : Finset Sweep.Line} {L : Sweep.Line}
        {M : ℕ} {D : Tests (Fin (624*C))},
      Core S T C m L B U → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ B → (∀ l ∈ U, touches Y l) → AllRules D M → B.card ≤ M →
      ∃ a : Fin (624*C) → ℝ, From Y a ∧ ∀ p ∈ B, contains D a (chart p) := by
  obtain ⟨N,h⟩ := Track.exact_lists (13*C) (by positivity)
  refine ⟨max (2*C) (C*N),?_⟩
  intro m big S B Y U T L M D core cap ys hit d bound
  obtain ⟨cm,n⟩ := max_le_iff.mp big
  have bn : N ≤ B.card := Nat.le_of_mul_le_mul_left (n.trans (min_sample core)) cp
  obtain ⟨p,hp,_⟩ := hit _ core.here
  obtain ⟨a,f,fix⟩ := core_basis core cm (by omega) ys ⟨p,hp⟩
  have busy : Track.Busy B U (13*C) := by
    intro x hx
    rw [mul_assoc]
    exact core.size.trans (Nat.mul_le_mul_left _ (core.busy x hx))
  unfold touches at hit
  choose! q mbr on using hit
  have sub : ∀ l ∈ U, l ∈ four B := fun _ e => (core.all _ e).1
  obtain ⟨R,size,all⟩ := h bn sub (q := q) (fun l hl => ⟨ys (mbr l hl),on l hl⟩) busy
  obtain ⟨g,W,place,good⟩ :=
    escape_placement (cap.subset core.sample) sub ys fix mbr d bound R size
  exact ⟨a,f,fun t ht => (good _ ht (Or.inl (all g W place t ht))).2⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.complete_list
