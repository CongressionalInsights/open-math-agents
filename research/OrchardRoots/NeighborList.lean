import OppositeMarks

/-!
# A bounded neighborhood at just one mark implies linear many predictable lines
-/

namespace OrchardRoots.Cuts
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Window (Uniform near Listed few_listed Reads)
variable {M H : ℕ} {E : ℝ² → Finset ℝ²}

/-- One source mark and one predicted mark determine a physical line. -/
lemma listed_lines (p : Trio S T y x z) (a : A ⊆ T)
    (bound : ∀ q ∈ S, (E q).card ≤ M)
    (ok : ∀ l ∈ A, Listed D (E (x l)) (z l)) :
    A.card ≤ ((2*M)^r * (Freeze.degree D)^2) * S.card := by
  have sub : A.image x ⊆ S := by
    intro q hq
    obtain ⟨j,e,rfl⟩ := mem_image.mp hq
    exact (p.first j (a e)).1
  refine (card_le_mul_card_image A (f := x) _ ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card sub))
  intro q hq
  rw [←card_image_of_injOn (f := z)]
  · refine (few_listed D (E q) _ ?_).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (bound q (sub hq))) _))
    intro u hu
    obtain ⟨l,g,rfl⟩ := mem_image.mp hu
    obtain ⟨j,e⟩ := mem_filter.mp g
    rw [←e]
    exact ok _ j
  intro l el j ej eq
  obtain ⟨d,f⟩ := mem_filter.mp el
  obtain ⟨e,g⟩ := mem_filter.mp ej
  exact p.unique (a d) (a e) (f.trans g.symm) eq

/-- The same dictionary at each source must work across all pivots.
The set of erased entries may be chosen separately for every target. -/
def Enclosed (T A : Finset Line) (v : Line → ℝ) (m b : ℕ)
    (x y : Line → ℝ²) (E : ℝ² → Finset ℝ²) (l : Line) :=
  ∃ W : Finset ℝ², b*(W.card+1) ≤ m ∧ ((A ∩ near T v m y l).image x) \ W ⊆ E (x l)

lemma enclosed_count (u : Uniform D C b s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (lo : s ≤ m) (hi : m ≤ S.card) (a : A ⊆ T)
    (bound : ∀ q ∈ S, (E q).card ≤ M) :
    C*(A.filter (Enclosed T A v m b x y E)).card <
      S.card^2 + C*(((2*M)^r * (Freeze.degree D)^2) * S.card) := by
  let F := A.filter (Enclosed T A v m b x y E)
  let P := Reads T A v y x z D m b
  have yes : C*(F.filter P).card ≤ C*(((2*M)^r * (Freeze.degree D)^2) * S.card) := by
    apply Nat.mul_le_mul_left
    apply listed_lines p ((filter_subset ..).trans ((filter_subset ..).trans a)) bound (D := D)
    intro l el
    obtain ⟨j,e⟩ := mem_filter.mp el
    obtain ⟨W,sm,sub⟩ := (mem_filter.mp j).2
    exact (e W sm).mono sub
  have no : C*(F.filter (fun i => ¬ P i)).card < S.card^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (filter_subset ..)))) (u.few cap p o lo hi a)
  change C*F.card < _
  rw [←card_filter_add_card_filter_not P,mul_add,add_comm]
  exact Nat.add_lt_add_of_lt_of_le no yes

lemma within_count (u : Uniform D C b s)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (p : Trio S T y x z)
    (o : Ordered S T h v) (lo : s ≤ m) (hi : m ≤ S.card) (bs : b ≤ s)
    (a : A ⊆ T) (bound : ∀ q ∈ S, (E q).card ≤ M)
    (inbox : ∀ l ∈ A, ∀ j ∈ A, j ∈ near T v m y l → x j ∈ E (x l)) :
    C*A.card < S.card^2 + C*(((2*M)^r * (Freeze.degree D)^2) * S.card) := by
  have eq : A.filter (Enclosed T A v m b x y E) = A := by
    refine filter_eq_self.mpr ?_
    intro l el
    refine ⟨∅,by simpa using bs.trans lo,?_⟩
    rw [sdiff_empty]
    intro q hq
    obtain ⟨j,e,rfl⟩ := mem_image.mp hq
    exact inbox _ el _ (mem_inter.mp e).1 (mem_inter.mp e).2
  simpa only [eq] using enclosed_count u cap p o lo hi a bound

end
end OrchardRoots.Cuts

#print axioms OrchardRoots.Cuts.listed_lines
#print axioms OrchardRoots.Cuts.enclosed_count
#print axioms OrchardRoots.Cuts.within_count
