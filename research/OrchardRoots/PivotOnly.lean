import CompleteList

/-!
# Most original four-point lines belong to a fully listed dense block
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

def ListedCore (S Y : Finset ℝ²) (T : Finset Sweep.Line) (D : Tests (Fin r))
    (C m : ℕ) (l : Sweep.Line) : Prop :=
  ∃ B U, Core S T C m l B U ∧
    (∀ L ∈ U, touches Y L) ∧
    ∃ a : Fin r → ℝ, From (Y ∩ B) a ∧ ∀ p ∈ B, contains D a (chart p)

def fails (S Y : Finset ℝ²) (T : Finset Sweep.Line) (D : Tests (Fin (arity C))) (m : ℕ) :=
  T.filter fun l => touches Y l ∧ ¬ListedCore S Y T D (140*C) m l

/-- A uniform list from pivot inputs alone, valid simultaneously for every mark
of an entire dense block containing the original line. -/
theorem pivot_only (C : ℕ) (cp : 0 < C) :
    ∃ m₀ : ℕ, ∀ M ≥ m₀, ∃ D : Tests (Fin (arity C)),
      (∀ y (A : Finset P), (∀ p ∈ A, contains D y p) → A.card ≤ (degree D)^2) ∧
      ∀ {S Y : Finset ℝ²} {T : Finset Sweep.Line} {m : ℕ},
      m₀ ≤ m → m ≤ M → m ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ S → (∀ l ∈ T, l ∈ four S) → C*(fails S Y T D m).card < S.card^2 := by
  obtain ⟨n,get⟩ := complete_list (140*C) (by positivity)
  refine ⟨n+1,?_⟩
  intro M _
  obtain ⟨D,d⟩ := all_rules (Fin (arity C)) (13*M)
  refine ⟨D,few_points D,?_⟩
  intro S Y T m big size mn cap ys sub
  by_contra! mass
  let W := fails S Y T D m
  have wt : W ⊆ T := filter_subset ..
  obtain ⟨L,B,U,core⟩ := dense_patch cap (T := W) (fun _ h => sub _ (wt h)) cp mass
    (by omega) mn
  have hit (l) (h : l ∈ U) : touches Y l := (mem_filter.mp (core.sub h)).2.1
  have own (l) (h : l ∈ U) : touches (Y ∩ B) l := by
    obtain ⟨y,hy,p⟩ := hit l h
    exact ⟨y,mem_inter.mpr ⟨hy,(core.all _ h).2 _ (ys hy) p⟩,p⟩
  obtain ⟨a,f,all⟩ := get m (by omega) core cap inter_subset_right own d
    (core.size.trans (Nat.mul_le_mul_left _ size))
  have root : Core S T (140*C) m L B U := { core with sub := core.sub.trans wt }
  exact (mem_filter.mp (core.sub core.here)).2.2 ⟨B,U,root,hit,a,f,all⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.pivot_only
