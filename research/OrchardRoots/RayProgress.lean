import LitLines

/-!
# A newly determined carrier increases the count at another endpoint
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
variable {A B D : Finset ℝ²} {i j : ℕ}

def level (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (A : Finset ℝ²) (p : ℝ²) :=
  if p ∈ A then 3 else min 2 (rays T q A p).card

def score (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (A : Finset ℝ²) :=
  ∑ p ∈ S, level T q A p

lemma score_le (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²)
    (A : Finset ℝ²) : score S T q A ≤ 3*S.card := by
  have h (p : ℝ²) : level T q A p ≤ 3 := by unfold level;split <;> omega
  exact (sum_le_sum (s := S) (g := fun _ => 3) fun i _ => h i).trans_eq
    (by rw [sum_const,smul_eq_mul,mul_comm])

lemma level_mono (ab : A ⊆ B) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (p : ℝ²) :
    level T q A p ≤ level T q B p := by
  have small := card_le_card (rays_mono ab T q p)
  by_cases h : p ∈ A
  · rw [level,level,if_pos h,if_pos (ab h)]
  rw [level,level,if_neg h]
  split <;> omega

lemma increase (ab : rise S T q A ⊆ B) (hl : l ∈ T) (old : ¬lit q A l) (new : lit q B l)
    (ha : a ∈ S) (al : a ∈ l) (ne : a ≠ q l) :
    level T q A a < level T q B a := by
  have no : a ∉ A := fun t => old ⟨a,t,al,ne⟩
  rw [level,level,if_neg no]
  split
  · omega
  rename_i out
  have few : ¬2 ≤ (rays T q A a).card :=
    fun e => out (ab (mem_union_right _ (mem_filter.mpr ⟨ha,e⟩)))
  have step : (rays T q A a).card < (rays T q B a).card := by
    apply card_lt_card
    refine ⟨rays_mono ((inc_rise ..).trans ab) ..,?_⟩
    have hit : l ∈ rays T q B a := mem_filter.mpr ⟨mem_filter.mpr ⟨hl,al⟩,new⟩
    exact fun back => old (mem_filter.mp (back hit)).2
  omega

lemma score_steps (ab : A ⊆ B) :
    score S T q A + (S.filter (fun a => level T q A a < level T q B a)).card ≤ score S T q B := by
  unfold score
  rw [card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro a _
  have h := level_mono ab T q a
  split <;> omega

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.increase
#print axioms OrchardRoots.Track.score_steps
