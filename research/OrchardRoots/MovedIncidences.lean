import SevenPlacements
import LargeLists

/-!
# Seven distinct positions of a marked point force distinct carriers up to linear loss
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

abbrev Inc := Sweep.Line × ℝ²

def flags (S : Finset ℝ²) (T : Finset Sweep.Line) : Finset Inc :=
  (T ×ˢ S).filter fun e => e.2 ∈ e.1

lemma mem_flags {e : Inc} : e ∈ flags S T ↔ (e.1 ∈ T ∧ e.2 ∈ S) ∧ e.2 ∈ e.1 := by
  rw [flags,mem_filter,mem_product]

lemma per_line {D : Finset Inc} (sub : ∀ l ∈ T, l ∈ four S) (within : D ⊆ flags S T)
    (cover : ∀ e ∈ D, e.1 ∈ U) : D.card ≤ U.card*4 := by
  apply Web.group_bound Prod.fst U cover
  intro l _ E ed same
  by_cases em : E.Nonempty
  · have spec : ∀ e ∈ E, (e.1 ∈ T ∧ e.2 ∈ S) ∧ e.2 ∈ e.1 :=
      fun _ he => mem_flags.mp (within (ed he))
    obtain ⟨e,he⟩ := em
    rw [←four_points (sub l (same e he ▸ (spec e he).1.1))]
    apply card_le_card_of_injOn Prod.snd
    · exact fun i hi => mem_filter.mpr ⟨(spec i hi).1.2,(same i hi) ▸ (spec i hi).2⟩
    exact fun i hi j hj h => Prod.ext ((same i hi).trans (same j hj).symm) h
  simp [not_nonempty_iff_eq_empty.mp em]

lemma flags_small (sub : ∀ l ∈ T, l ∈ four S) : (flags S T).card ≤ S.card^2 := by
  have h := per_line sub (D := flags S T) Subset.rfl (U := T) (fun _ e => (mem_flags.mp e).1.1)
  have m := (pair_bound (S := S) (A := T) sub).trans
    (Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1))
  rw [sq]
  omega

def collides (f : Fin 7 → ℝ² → ℝ²) (w : Fin 7 → Sweep.Line → Sweep.Line)
    (ij : Fin 7 × Fin 7) (e : Inc) : Prop :=
  w ij.1 e.1 = w ij.2 e.1 ∧ f ij.1 e.2 ≠ f ij.2 e.2

lemma per_collision (sub : ∀ l ∈ T, l ∈ four S) (h : ∀ i, Placement S T q (f i) (w i))
    (ij : Fin 7 × Fin 7) :
    ((flags S T).filter (collides f w ij)).card ≤ S.card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ he => (mem_flags.mp (mem_filter.mp he).1).1.2
  have spec : ∀ e ∈ (flags S T).filter (collides f w ij), e.1 ∈ T ∧
      line[ℝ, f ij.1 e.2, f ij.2 e.2] = w ij.1 e.1 := by
    intro e he
    obtain ⟨m,eq,ne⟩ := mem_filter.mp he
    obtain ⟨⟨lt,ps⟩,pl⟩ := mem_flags.mp m
    exact ⟨lt,line_through ((h ij.1).rich _ lt) ((h ij.1).map _ lt _ ps pl)
      (eq.symm ▸ (h ij.2).map _ lt _ ps pl) ne⟩
  intro e he r hr eq
  refine Prod.ext ((h ij.1).distinct sub (spec e he).1 (spec r hr).1 ?_) eq
  rw [←(spec e he).2,←(spec r hr).2,eq]

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.flags_small
#print axioms OrchardRoots.Track.per_collision
