import SameCarrier

/-!
# Reconstructing points from a pivot and one known nonpivot on each of two lines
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

def lit (q : Sweep.Line → ℝ²) (A : Finset ℝ²) (l : Sweep.Line) :=
  ∃ p ∈ A, p ∈ l ∧ p ≠ q l

def rays (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (A : Finset ℝ²) (p : ℝ²) :=
  (star T p).filter (lit q A)

def rise (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (A : Finset ℝ²) :=
  A ∪ S.filter (fun p => 2 ≤ (rays T q A p).card)

def stages (S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (A : Finset ℝ²) :
    ℕ → Finset ℝ²
  | 0 => A ∪ T.image q
  | i+1 => rise S T q (stages S T q A i)

lemma rays_mono (ab : A ⊆ B) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) (p : ℝ²) :
    rays T q A p ⊆ rays T q B p := by
  intro l hl
  obtain ⟨s,r,m,h,d⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨s,r,ab m,h,d⟩

lemma inc_rise (A S : Finset ℝ²) (T : Finset Sweep.Line) (q : Sweep.Line → ℝ²) :
    A ⊆ rise S T q A := subset_union_left

lemma rise_mono (ab : A ⊆ B) (S : Finset ℝ²) (T : Finset Sweep.Line)
    (q : Sweep.Line → ℝ²) : rise S T q A ⊆ rise S T q B :=
  union_subset_union ab fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    (mem_filter.mp h).2.trans (card_le_card (rays_mono ab T q _))⟩

lemma stages_mono (ab : A ⊆ B) (S : Finset ℝ²) (T : Finset Sweep.Line)
    (q : Sweep.Line → ℝ²) (i : ℕ) : stages S T q A i ⊆ stages S T q B i := by
  induction i with
  | zero => exact union_subset_union ab Subset.rfl
  | succ i ih => exact rise_mono ih S T q

lemma stages_increase (S : Finset ℝ²) (T : Finset Sweep.Line)
    (q : Sweep.Line → ℝ²) (A : Finset ℝ²) : Monotone (stages S T q A) :=
  monotone_nat_of_le_succ fun _ => inc_rise .. 

lemma seed (i : ℕ) : A ∪ T.image q ⊆ stages S T q A i :=
  stages_increase S T q A (Nat.zero_le i)

lemma stages_in (piv : History.Marked S T q) (sub : A ⊆ S) (i : ℕ) :
    stages S T q A i ⊆ S := by
  induction i with
  | zero =>
    apply union_subset sub
    intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    exact (piv l hl).1
  | succ i ih => exact union_subset ih (filter_subset ..)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.stages_in
