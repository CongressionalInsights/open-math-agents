import MovedIncidences

/-!
# Seven distinct images of an incident label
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

def seven (f : Fin 7 → ℝ² → ℝ²) (e : Inc) : Prop :=
  Function.Injective fun i => f i e.2

lemma seven_flags_count (sub : ∀ l ∈ T, l ∈ four S)
    (h : ∀ i, Placement S T q (f i) (w i)) :
    ((flags S T).filter (seven f)).card ≤
      (T.filter (fun l => Function.Injective fun i => w i l)).card*4 + 49*S.card := by
  apply Web.two_cases (fun e => Function.Injective fun i => w i e.1)
  · intro A ha same
    exact per_line sub (Subset.trans ha (filter_subset ..))
      (fun e he => mem_filter.mpr ⟨(mem_flags.mp (mem_filter.mp (ha he)).1).1.1,same e he⟩)
  intro A ha none
  let W := (univ : Finset (Fin 7 × Fin 7))
  let U := fun ij => (flags S T).filter (collides f w ij)
  have cover : A ⊆ W.biUnion U := by
    intro e he
    obtain ⟨m,inj⟩ := mem_filter.mp (ha he)
    have no := none e he
    unfold Function.Injective at no
    push Not at no
    obtain ⟨i,j,same,diff⟩ := no
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨m,same,fun eq => diff (inj eq)⟩⟩
  calc
    _ ≤ ∑ ij ∈ W, (U ij).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _ ∈ W, S.card := sum_le_sum fun ij _ => per_collision sub h ij
    _ = _ := by simp [W]

lemma seven_flags (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {q : Sweep.Line → ℝ²}
      {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line},
      N ≤ S.card → (∀ l ∈ T, l ∈ four S) → History.Marked S T q →
      (∀ i, Placement S T q (f i) (w i)) →
      K*((flags S T).filter (seven f)).card < S.card^2 := by
  obtain ⟨N,few⟩ := seven_placements (8*K) (by omega)
  refine ⟨max N (98*K),?_⟩
  intro S T q f w big sub pivot h
  let V := T.filter (fun l => Function.Injective fun i => w i l)
  have sv : V ⊆ T := filter_subset .. 
  have o : Copies S V q f w := ⟨fun _ hl => sub _ (sv hl),fun _ hl => pivot _ (sv hl),
    fun i => (h i).restrict sv,fun _ hl => (mem_filter.mp hl).2⟩
  obtain ⟨b,t⟩ := max_le_iff.mp big
  have se := few b o
  have lt : 2*K*(V.card*4+49*S.card) < 2*S.card^2 := by
    have e := Nat.mul_le_mul_right S.card t
    nlinarith only [e,se]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left K (seven_flags_count sub h))
    (lt_of_mul_lt_mul_left (by rw [←mul_assoc];exact lt) (by decide : 0 ≤ (2:ℕ)))

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.seven_flags
