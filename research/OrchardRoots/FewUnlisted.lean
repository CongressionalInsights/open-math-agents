import EscapePlacement

/-!
# A common finite list from pivot data alone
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

theorem few_unlisted (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {B Y : Finset ℝ²} {U : Finset Sweep.Line}
      {M r : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ},
      N ≤ B.card → NonCollinearFor 5 (B : Set ℝ²) → (∀ l ∈ U, l ∈ four B) →
      Y ⊆ B → Fixes B Y a → (∀ l ∈ U, touches Y l) →
      AllRules D M → B.card ≤ M → K*(U.filter (unlisted B D a)).card < B.card^2 := by
  obtain ⟨N,choose⟩ := Track.six_choices K kp
  refine ⟨N,?_⟩
  intro B Y U M r D a big cap sub ys fix hit d bn
  unfold touches at hit
  choose! q m e using hit
  obtain ⟨R,size,works⟩ := choose big sub (q := q)
    (fun l hl => ⟨ys (m l hl),e l hl⟩)
  obtain ⟨g,L,p,yes⟩ := escape_placement cap sub ys fix m d bn R size
  apply lt_of_le_of_lt _ (works g L p)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro l hl
  obtain ⟨lu,t,ht,tl,no⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨lu,t,ht,tl,fun e => no (yes t ht (Or.inl e)).2⟩

theorem core_list (C K : ℕ) (cp : 0 < C) (kp : 0 < K) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ {S B Y : Finset ℝ²} {U T : Finset Sweep.Line} {L : Sweep.Line}
        {D : Tests (Fin (624*C))},
      Core S T C m L B U → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ B → (∀ l ∈ U, touches Y l) → AllRules D (13*m) →
      ∃ a : Fin (624*C) → ℝ, From Y a ∧
        K*(U.filter (unlisted B D a)).card < m^2 := by
  obtain ⟨N,h⟩ := few_unlisted (13^2*K) (by positivity)
  refine ⟨max (2*C) (C*N),?_⟩
  intro m big S B Y U T L D core cap ys hit d
  obtain ⟨cm,n⟩ := max_le_iff.mp big
  have bn : N ≤ B.card := Nat.le_of_mul_le_mul_left (n.trans (min_sample core)) cp
  obtain ⟨p,hp,_⟩ := hit _ core.here
  obtain ⟨a,f,fix⟩ := core_basis core cm (by omega) ys ⟨p,hp⟩
  refine ⟨a,f,?_⟩
  have q := (h bn (cap.subset core.sample) (U := U) (fun l hl => (core.all l hl).1)
    ys fix hit d core.size).trans_le (Nat.pow_le_pow_left core.size 2)
  rw [mul_pow,mul_assoc] at q
  exact Nat.lt_of_mul_lt_mul_left q

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.few_unlisted
#print axioms OrchardRoots.Shift.core_list
