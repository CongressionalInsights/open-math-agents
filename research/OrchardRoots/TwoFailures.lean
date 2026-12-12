import Guarded
import RankGaps
import ZoneCost

/-!
# Bounding simultaneous failures outside the rare seven-line configurations
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

open MvPolynomial
variable {F : Model r} {w : Fin r → ℚ} {c d : Line → Bool} {a : Finset ℝ²}

def Threshold (r k : ℕ) : Prop :=
  ∀ {D : Finset Line} (v : Line → ℝ) (P Q : Line → Line → Prop),
    k ≤ D.card → Block D v r (fun i j => ¬ P i j) ∨
      Block D v r (fun i j => ¬ Q i j) ∨ Block D v 7 (fun i j => P i j ∧ Q i j)

lemma threshold (r : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ Threshold r k := by
  obtain ⟨k,_,h⟩ := tri_choice r 7
  exact ⟨k+2,by omega,fun v P Q n => h v P Q (by omega)⟩

def doubleLoss (T : Finset Line) (v : Line → ℝ) (m : ℕ) (E : Finset (ℝ² × ℝ²))
    (y x z : Line → ℝ²) (c d : Line → Bool) (F : Model r) (w : Fin r → ℚ) :=
  T.filter fun L => ¬Able T v m E y x c F w L ∧ ¬Able T v m E y z d F w L

theorem limit_loss (o : Ordered S T h v) (p : Trio S T y x z) (g : Partition S T v m y)
    (u : Universal R m F) (nz : aeval (fun i => (w i : ℝ)) F ≠ 0) (tr : Threshold r k)
    (ss : D ⊆ doubleLoss T v m E y x z c d F w) (none : Disjoint D (foci T v m E y x z)) :
    Occupancy S T D v m y g R k := by
  intro V U a L core vu vd eq
  have vt := vu.trans core.sub
  have same (i) (hi : i ∈ V) (j) (hj : j ∈ V) : y j = y i :=
    chart.injective ((g.anchor _ (vt hj)).symm.trans ((congrArg (fun b : Key Pt => b.1.1)
      (eq j hj i hi)).trans (g.anchor _ (vt hi))))
  have inj : Set.InjOn v (↑V) := by
    intro i hi j hj e
    have py := p.pivot _ (vt hi)
    exact o.unique p.sub py.1 (vt hi) py.2 (vt hj)
      (same i hi j hj ▸ (p.pivot _ (vt hj)).2) e
  have near (i) (hi : i ∈ V) (j) (hj : j ∈ V) (lt : v j < v i) :=
    g.close _ (vt hi) _ (vt hj) (eq i hi j hj) lt
  by_contra! big
  rcases tr v (Held E x) (Held E z) big.le with h|h|h
  · obtain ⟨M,a,s⟩ := recover_one u nz core p.pivot p.first vu inj same near h c
    exact (mem_filter.mp (ss (vd a))).2.1 s
  · obtain ⟨M,a,s⟩ := recover_one u nz core p.pivot p.last vu inj same near h d
    exact (mem_filter.mp (ss (vd a))).2.2 s
  obtain ⟨M,a,s⟩ := focus_of_block vt inj same near h
  exact disjoint_left.mp none (vd a) s

theorem double_budget (o : Ordered S T h v) (p : Trio S T y x z)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (mp : 0 < m) (ms : m ≤ S.card)
    (u : Universal R m F) (nz : aeval (fun i => (w i : ℝ)) F ≠ 0) (tr : Threshold r k)
    (E : Finset (ℝ² × ℝ²)) (c d : Line → Bool) :
    R*m*((doubleLoss T v m E y x z c d F w) \ (foci T v m E y x z)).card ≤
      (R*k*74+70*m)*S.card^2 := by
  obtain ⟨g⟩ := partition cap o p.sub p.pivot mp ms
  exact occupancy_bound p.sub g k R (sdiff_subset.trans (filter_subset ..))
    (limit_loss o p g u nz tr sdiff_subset (disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)))

end
end OrchardRoots.History

#print axioms OrchardRoots.History.double_budget
