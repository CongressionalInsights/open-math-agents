import JointSparsity

/-! Uniform joint-shape bounds under weighted projective changes of chart.
Indices label the same original carriers in every chart. Up to four marks
may lie at infinity; only finite quadruples are counted in each subfamily. -/
namespace PinnedTriples.Atlas
open Finset GreenIteration.Ratio
open scoped Classical
abbrev Pt := ℝ × ℝ

def Realized {I : Type} (n k h : ℕ) (L : Finset I) : Prop :=
  ∃ (S : Finset Pt) (A B : I → Pt) (u v : I → ℝ) (K D : Finset ℝ),
    n ≤ S.card + 4 ∧ S.card ≤ n ∧
    (∀ p q : Pt, (S.filter (fun x => x ∈ line[ℝ,p,q])).card ≤ 4) ∧
    K.card ≤ k ∧ D.card ≤ h ∧ Set.InjOn (fun i => (B i,A i)) (L : Set I) ∧
    ∀ i ∈ L, A i ∈ S ∧ B i ∈ S ∧ u i • B i + (1-u i) • A i ∈ S ∧
      v i • B i + (1-v i) • A i ∈ S ∧ u i ≠ 0 ∧ u i ≠ 1 ∧ v i ≠ 0 ∧ v i ≠ u i ∧
      (v i-u i)/(v i*(1-u i)) ∈ K ∧ v i-u i ∈ D

theorem uniform_charts (k h : ℕ) (ε p : ℝ) (he : 0 < ε) (hp : 0 < p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {I J : Type} (C : Finset J) (w : J → ℝ)
      (U : Finset I) (L : J → Finset I),
      (∀ j ∈ C, 0 ≤ w j) → (∑ j ∈ C, w j) = 1 →
      (∀ j ∈ C, L j ⊆ U ∧ Realized n k h (L j)) →
      p * U.card ≤ ∑ j ∈ C, w j * (L j).card →
      (U.card : ℝ) < ε*(n : ℝ)^2 := by
  classical
  obtain ⟨N,bnd⟩ := joint_sparse (V:=Pt) k h (mul_pos hp he)
  refine ⟨N+4,?_⟩
  intro n large I J C w U L pos norm rep mass
  have each (j) (hj : j ∈ C) : ((L j).card : ℝ) < p*ε*(n : ℝ)^2 := by
    obtain ⟨_,S,A,B,u,v,K,D,lo,hi,cap,hk,hh,inj,marks⟩ := rep j hj
    apply (bnd S (by omega) cap (L j) A B u v K D hk hh inj marks).trans_le
    gcongr
  obtain ⟨j,hj,hp'⟩ : ∃ j ∈ C, 0 < w j := by
    by_contra! h
    have z := sum_eq_zero (fun i hi => le_antisymm (h i hi) (pos i hi))
    linarith
  have lt : (∑ j ∈ C, w j * (L j).card) < ∑ j ∈ C, w j * (p*ε*(n : ℝ)^2) :=
    sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (each i hi).le (pos i hi))
      ⟨j,hj,mul_lt_mul_of_pos_left (each j hj) hp'⟩
  rw [← sum_mul,norm,one_mul,mul_assoc] at lt
  exact (mul_lt_mul_iff_right₀ hp).mp (mass.trans_lt lt)

end PinnedTriples.Atlas
#print axioms PinnedTriples.Atlas.uniform_charts
