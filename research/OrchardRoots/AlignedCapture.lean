import DenseRatio
import Separate

/-!
# Curve capture from k + 3 aligned joins

Each record uses a marked pivot and k+3 different joins through it.
Row labels give the first endpoints of the joins, column labels the
other endpoints. The same slots may be used across all the records.
See Table and Cell for the precise uniqueness and separation conditions.
-/

namespace OrchardRoots.Motion
open Finset MvPolynomial
open scoped Classical
noncomputable section

theorem avoid_sparse (ι : Type) [Fintype ι] (k K : ℕ)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → avoids A n L d →
      Table A S x z y s → K*S.card < n^2 := by
  obtain ⟨d,L,B,lp,bp,force⟩ := dense_ratio ι hk m K hK
  have cp : 0 < colCost B * 3 := by unfold colCost; positivity
  obtain ⟨M,small⟩ := Spatial.agreement_sparse k (colCost B * 3) hk cp
  refine ⟨d,L,M + colCost B * k + 1,lp,?_⟩
  intro I n A S x z y s hn an cap av o
  have h : 0 < n := by omega
  by_contra! dense
  obtain ⟨i,j,ij,T,ts,dt,f,_,eq⟩ := force h an cap av o dense
  obtain ⟨U,ut,du,g,gg⟩ :=
    paired_ratios (o.sub ts) h an cap (by omega) dt i j ij f eq
  obtain ⟨u,v,nu,nv,bound⟩ :=
    separate (o.sub (ut.trans ts)) h du i j ij f g (fun a ha => eq a (ut ha)) gg
  exact bound.not_gt (small n (by omega) A an cap u v (fun p _ => nu p) (fun p _ => nv p))

lemma reciprocal_budget (δ : ℝ) (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ n t : ℕ, δ*(n:ℝ)^2 ≤ t → n^2 ≤ K*t := by
  obtain ⟨K,hk⟩ := exists_nat_gt δ⁻¹
  have pos : 0 < (K:ℝ) := (inv_pos.mpr hd).trans hk
  have q : (1:ℝ) ≤ K*δ := by rw [← div_le_iff₀ hd,one_div]; exact hk.le
  refine ⟨K,by exact_mod_cast pos,?_⟩
  intro n t dt
  have e : (n : ℝ)^2 ≤ K*t := calc
    _ ≤ K*δ*(n:ℝ)^2 := le_mul_of_one_le_left (by positivity) q
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left dt pos.le
  exact_mod_cast e

def Capture (A : Finset P) (n d : ℕ) (c : ℝ) : Prop :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c*n ≤ ((A.filter fun p => value F p = 0).card : ℝ)

/-- The bound is uniform in the input lists and their incidence graph. -/
theorem table_curve (ι : Type) [Fintype ι] (k : ℕ) (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s →
      δ*(n : ℝ)^2 ≤ S.card → Capture A n d c := by
  obtain ⟨K,kp,lower⟩ := reciprocal_budget δ hd
  obtain ⟨d,L,N,lp,few⟩ := avoid_sparse ι k K hk kp m
  have pos : 0 < (L:ℝ) := by exact_mod_cast lp
  refine ⟨d,(L:ℝ)⁻¹,inv_pos.mpr pos,N,?_⟩
  intro I n A S x z y s hn an cap o mass
  have no : ¬ avoids A n L d := fun av => (few hn an cap av o).not_ge (lower _ _ mass)
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,sf,h⟩ := no
  exact ⟨F,nf,sf,(inv_mul_le_iff₀ pos).mpr (by exact_mod_cast h.le)⟩

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.avoid_sparse
#print axioms OrchardRoots.Motion.table_curve
