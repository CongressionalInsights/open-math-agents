import PassReading

/-!
# A dense core retains at least half of its required mass on regular lines
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}
variable {Y : Finset ℝ²} {a : Fin r → ℝ} {p : ↥B} {H : Sweep.Line}

lemma regular_size (m0 : m^2 ≤ C*U.card)
    (few : 4*C*(U.filter (Wide B a)).card < m^2)
    (loss : 4*C*(U.filter (TangentLoss B a)).card ≤ m^2) :
    m^2 ≤ 2*C*(U.filter (Regular B a)).card := by
  have s : U ⊆ U.filter (Regular B a) ∪ U.filter (Wide B a) ∪ U.filter (TangentLoss B a) := by
    intro l hl
    by_cases w : Wide B a l
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,w⟩))
    by_cases t : TangentLoss B a l
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,t⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,w,t⟩))
  have q := m0.trans (Nat.mul_le_mul_left C ((card_le_card s).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))))
  rw [mul_add,mul_add] at q
  rw [mul_assoc] at few loss ⊢
  omega

theorem regular_core (C : ℕ) (cp : 0 < C) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ {S B Y : Finset ℝ²} {U T : Finset Sweep.Line} {L : Sweep.Line},
      Core S T C m L B U → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ B → (∀ l ∈ U, touches Y l) →
      ∃ a : Fin (624*C) → ℝ, From Y a ∧ Fixes B Y a ∧
        ∃ W ⊆ U, m^2 ≤ 2*C*W.card ∧ ∀ l ∈ W, Regular B a l := by
  obtain ⟨N,h⟩ := few_wide (13^2*(4*C)) (by positivity)
  refine ⟨max (52*C) (C*N),?_⟩
  intro m big S B Y U T L core cap ys hit
  obtain ⟨cm,n⟩ := max_le_iff.mp big
  have bn : N ≤ B.card := Nat.le_of_mul_le_mul_left (n.trans (min_sample core)) cp
  obtain ⟨p,hp,_⟩ := hit _ core.here
  obtain ⟨a,f,fix⟩ := core_basis core (by omega) (by omega) ys ⟨p,hp⟩
  have sub (l) (hl : l ∈ U) := (core.all l hl).1
  refine ⟨a,f,fix,_,filter_subset (Regular B a) U,regular_size core.dense ?_ ?_,
    fun _ e => (mem_filter.mp e).2⟩
  · have q := (h bn (cap.subset core.sample) sub ys fix hit).trans_le
      (Nat.pow_le_pow_left core.size 2)
    rw [mul_pow,mul_assoc] at q
    exact Nat.lt_of_mul_lt_mul_left q
  calc
    _ ≤ 4*C*(13*m) := Nat.mul_le_mul_left _ ((radial_loss sub a).trans core.size)
    _ = (52*C)*m := by ring
    _ ≤ m^2 := by rw [sq];exact Nat.mul_le_mul_right m cm

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.regular_core
