import SameCarrier

/-!
# Seven different images of one mark force seven images of many other marks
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

def splitLabels (S : Finset ℝ²) (f : Fin 7 → ℝ² → ℝ²) :=
  S.filter fun a => Function.Injective (fun i => f i a)

lemma propagate (sub : ∀ l ∈ T, l ∈ four S) (piv : History.Marked S T q)
    (h : ∀ i, Placement S T q (f i) (w i))
    (hp : p ∈ S) (sep : Function.Injective (fun i => f i p)) :
    (star T p).card ≤ 49 + (splitLabels S f).card := by
  let D := (splitLabels S f).erase p
  have n : p ∉ D := notMem_erase _ _
  have drop := Sweep.lost_at sub n
  let W := (univ : Finset (Fin 7 × Fin 7))
  let F := fun ij : Fin 7 × Fin 7 => (star T p).filter (fun l =>
    ij.1 ≠ ij.2 ∧ w ij.1 l = w ij.2 l)
  have bound (ij : Fin 7 × Fin 7) : (F ij).card ≤ 1 := by
    by_cases same : ij.1 = ij.2
    · simp [F,same]
    refine (card_le_card ?_).trans ((h ij.1).one_collision (h ij.2) sub hp (sep.ne same))
    exact fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.2⟩
  have all : ((T.filter (Sweep.free D)).filter fun l => p ∈ l) ⊆ W.biUnion F := by
    intro l hl
    obtain ⟨m,pl⟩ := mem_filter.mp hl
    obtain ⟨lt,fr⟩ := mem_filter.mp m
    obtain ⟨a,ha,al,ne,diff⟩ := third_point (sub _ lt) p (q l)
    have no : ¬Function.Injective (fun i => f i a) :=
      fun e => fr a (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ha,e⟩⟩) al
    unfold Function.Injective at no
    push Not at no
    obtain ⟨i,j,e,d⟩ := no
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨lt,pl⟩,d,
      (h i).same_line (h j) piv lt ha al diff e⟩⟩
  refine drop.trans (Nat.add_le_add ?_ (card_le_card (erase_subset ..)))
  refine (card_le_card all).trans (card_biUnion_le.trans ?_)
  have low : ∑ ij ∈ W, (F ij).card ≤ ∑ _ ∈ W, (1:ℕ) := sum_le_sum fun ij _ => bound ij
  simpa [W] using low

lemma split_cost (busy : Busy S T C) (f : Fin 7 → ℝ² → ℝ²) :
    (splitLabels S f).card*S.card ≤ C*((flags S T).filter (seven f)).card := by
  let U := (flags S T).filter (seven f)
  let D := splitLabels S f
  have c : U.card = ∑ p ∈ D, (U.filter fun a => a.2 = p).card := by
    apply card_eq_sum_card_fiberwise (f := Prod.snd)
    intro e he
    exact mem_filter.mpr ⟨(mem_flags.mp (mem_filter.mp he).1).1.2,(mem_filter.mp he).2⟩
  have b (p : ℝ²) (hp : p ∈ D) : S.card ≤ C*(U.filter fun a => a.2 = p).card := by
    obtain ⟨ps,inj⟩ := mem_filter.mp hp
    refine (busy p ps).trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun l => (l,p))
    · intro l hl
      obtain ⟨lt,pl⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_flags.mpr ⟨⟨lt,ps⟩,pl⟩,inj⟩,rfl⟩
    exact fun _ _ _ _ e => congrArg Prod.fst e
  change D.card*S.card ≤ C*U.card
  rw [c,mul_sum]
  exact (show D.card*S.card = ∑ _ ∈ D, S.card by rw [sum_const,smul_eq_mul]).le.trans
    (sum_le_sum b)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.propagate
#print axioms OrchardRoots.Track.split_cost
