import CurveBlock

/-!
# Most original lines meeting an arbitrary set Y occur in a common-curve block generated just by Y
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

lemma Block.larger {V : Finset Sweep.Line} {Y : Finset ℝ²}
    (h : Block S Y V D C m L) (s : V ⊆ T) :
    Block S Y T D C m L := by
  obtain ⟨a,p,W,u,t,j,g⟩ := h
  exact ⟨a,p,W,u.trans s,t,j,g⟩

def arity (C : ℕ) := 624*(140*C)

def missed (S Y : Finset ℝ²) (T : Finset Sweep.Line) (D : Finset (Rule (Fin (arity C))))
    (m : ℕ) :=
  T.filter fun l => touches Y l ∧ ¬ Block S Y T D (140*C) m l

/-- The same formula works for every pivot set and every family of original
four-point lines. The arity is independent of the scale. -/
theorem pivot_blocks (C : ℕ) (cp : 0 < C) :
    ∃ m₀ : ℕ, ∀ M ≥ m₀, ∃ D : Finset (Rule (Fin (arity C))),
      (∀ a, curve D a ≠ 0 ∧ (curve D a).totalDegree ≤ degree D) ∧
      ∀ {S Y : Finset ℝ²} {T : Finset Sweep.Line} {m : ℕ},
      m₀ ≤ m → m ≤ M → m ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ S → (∀ l ∈ T, l ∈ four S) → C*(missed S Y T D m).card < S.card^2 := by
  obtain ⟨n,get⟩ := core_cover (140*C) (2*(140*C)) (by positivity) (by positivity)
  refine ⟨n+1,?_⟩
  intro M _
  obtain ⟨D,d⟩ := universal_list (Fin (arity C)) (13*M)
  refine ⟨D,fun a => ⟨curve_ne D a,curve_degree D a⟩,?_⟩
  intro S Y T m big size mn cap ys sub
  by_contra! mass
  let W := missed S Y T D m
  have wt : W ⊆ T := filter_subset ..
  have mp : 0 < m := by omega
  obtain ⟨L,B,U,core⟩ := dense_patch cap (T := W) (fun _ h => sub _ (wt h)) cp mass mp mn
  have test : TestList D (13*m) := fun I _ q =>
    d I (q.trans (Nat.mul_le_mul_left 13 size))
  have hit (l) (h : l ∈ W) := (mem_filter.mp h).2.1
  obtain ⟨l,h,b⟩ := block_of_core (D := D) core ys hit (by
    intro Z zb ne
    obtain ⟨a,f,_,t⟩ := get m (by omega) core cap zb ne test
    exact ⟨a,f,t⟩) mp
  exact (mem_filter.mp h).2.2 (b.larger wt)

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.pivot_blocks
