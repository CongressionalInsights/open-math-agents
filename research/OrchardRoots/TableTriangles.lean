import Mathlib

/-!
# A dense partial Latin table has a color meeting both endpoints of many original records
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open SimpleGraph SimpleGraph.TripartiteFromTriangles
open SimpleGraph.TripartiteFromTriangles.Graph

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [Fintype α] [Fintype β] [Fintype γ]
  {m C R D K : ℕ}

def returns (t : Finset (α × β × γ)) (c : γ) :=
  t.filter fun e => (∃ b, (e.1,b,c) ∈ t) ∧ (∃ a, (a,e.2.1,c) ∈ t)

lemma triangle_cover (t : Finset (α × β × γ)) :
    ((graph t).cliqueFinset 3).card ≤ ∑ c, (returns t c).card := by
  let tag (c : γ) (e : α × β × γ) := toTriangle (e.1,e.2.1,c)
  have sub : (graph t).cliqueFinset 3 ⊆
      univ.biUnion (fun c => (returns t c).image (tag c)) := by
    intro s hs
    rw [mem_cliqueFinset_iff,SimpleGraph.is3Clique_iff] at hs
    obtain ⟨x,y,z,a,b,c,rfl⟩ := hs
    obtain ⟨i,j,k,e,m,n,p⟩ := graph_triple a b c
    obtain ⟨r,u⟩ := in₀₁_iff.mp m
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr
      ⟨(i,j,r),mem_filter.mpr ⟨u,in₀₂_iff.mp n,in₁₂_iff.mp p⟩,e⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))

abbrev pop (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] :=
  Fintype.card α + Fintype.card β + Fintype.card γ

omit [DecidableEq α] [DecidableEq β] [DecidableEq γ] in
lemma first_two (t : Finset (α × β × γ)) [ExplicitDisjoint t] :
    t.card ≤ (pop α β γ)^2 := by
  have h : t.card ≤ (univ : Finset (α × β)).card := by
    refine card_le_card_of_injOn (fun e => (e.1,e.2.1)) (fun _ _ => mem_univ _) ?_
    rintro ⟨a,b,c⟩ u ⟨a',b',c'⟩ v e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [ExplicitDisjoint.inj₂ u v]
  rw [card_univ,Fintype.card_prod] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul (by unfold pop;omega) (by unfold pop;omega))

lemma dense_triangles (R C : ℕ) (rp : 0 < R) (cp : 0 < C) :
    ∃ D : ℕ, 0 < D ∧ ∀ (α β γ : Type) [DecidableEq α] [DecidableEq β] [DecidableEq γ]
      [Fintype α] [Fintype β] [Fintype γ] (t : Finset (α × β × γ)) [ExplicitDisjoint t],
      ∀ m, pop α β γ ≤ R*m → m^2 ≤ C*t.card →
        (pop α β γ)^3 ≤ D*((graph t).cliqueFinset 3).card := by
  let ε : ℝ := (1 : ℝ) / (C*R^2 : ℕ)
  have pos : 0 < ε := by unfold ε; positivity
  have bp := triangleRemovalBound_pos pos
  obtain ⟨D,e⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  have dp : 0 < (D : ℝ) := lt_trans (by positivity) e
  refine ⟨D,by exact_mod_cast dp,?_⟩
  intro α β γ _ _ _ _ _ _ t _ m n h
  have card : (pop α β γ)^2 ≤ (C*R^2)*t.card := calc
    _ ≤ (R*m)^2 := Nat.pow_le_pow_left n _
    _ = R^2*m^2 := by ring
    _ ≤ R^2*(C*t.card) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
  have real_bd : ε * ((pop α β γ)^2 : ℕ) ≤ (t.card : ℝ) := by
    rw [show ε = 1 / (C*R^2 : ℕ) by rfl,one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast card
  have hit := (farFromTriangleFree t real_bd).le_card_cliqueFinset
  rw [Fintype.card_sum,Fintype.card_sum,←add_assoc] at hit
  have up : 1 ≤ (D : ℝ)*triangleRemovalBound ε := ((div_lt_iff₀ bp).mp e).le
  have q := mul_le_mul_of_nonneg_right up (pow_nonneg
    (Nat.cast_nonneg (α := ℝ) (pop α β γ)) 3)
  rw [one_mul,mul_assoc] at q
  exact_mod_cast q.trans (mul_le_mul_of_nonneg_left hit dp.le)

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.triangle_cover
#print axioms OrchardRoots.Window.dense_triangles
