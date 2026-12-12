import CountFrames

/-!
# Regular pairs with enough edges left after two restrictions
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {G : SimpleGraph α} {K L R M : ℕ}
    {U V W Z A B X Y : Finset α} {x y z w : α}
open SzemerediRegularity
variable {δ ε : ℝ}

def tolerance (K : ℕ) : ℝ := 1/(8*(K:ℝ)^2)

lemma tolerance_bound (kp : 0 < K) : tolerance K ≤ 1/(K:ℝ) := by
  have w : (1:ℝ) ≤ K := by exact_mod_cast kp
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma adequate (el : ε ≤ 1/(K:ℝ)) (kp : 0 < K)
    (q : G.IsUniform ε U V) (strong : 2/(K:ℝ) ≤ G.edgeDensity U V)
    (he : ε = tolerance K) : Sturdy G K U V := by
  intro A a B b u v
  by_cases z : A.card*B.card = 0
  · rw [z]
    exact Nat.zero_le _
  have ap : 0 < A.card := Nat.pos_of_ne_zero fun l => z (by rw [l,zero_mul])
  have bp : 0 < B.card := Nat.pos_of_ne_zero fun l => z (by rw [l,mul_zero])
  have conv (x y : ℕ) (hi : x ≤ 8*K^2*y) : (x:ℝ)*ε ≤ y := by
    rw [he,tolerance,←mul_div_assoc,mul_one]
    exact (div_le_iff₀' (by positivity)).mpr (by exact_mod_cast hi)
  have d := (abs_sub_lt_iff.mp (q a b (conv _ _ u) (conv _ _ v))).2
  have r : 1/(K:ℝ) ≤ G.edgeDensity A B := by
    linarith [show (2:ℝ)/K = 1/K + 1/K by ring]
  rw [SimpleGraph.edgeDensity_def] at r
  push_cast at r
  have f := (div_le_div_iff₀ (by positivity) (by positivity)).mp r
  rw [one_mul,mul_comm _ (K:ℝ)] at f
  exact_mod_cast f

variable [Fintype α] {P : Finpartition (univ : Finset α)}

def excluded (P : Finpartition (univ : Finset α)) (G : SimpleGraph α) (ε δ : ℝ) :=
  ((P.nonUniforms G ε).biUnion fun (X,Y) => X ×ˢ Y) ∪ P.parts.biUnion offDiag ∪
    (P.sparsePairs G δ).biUnion fun (X,Y) => G.interedges X Y

lemma retained (kp : 0 < K) (e : G.Adj x y)
    (i : (x,y) ∉ excluded P G (tolerance K) (2/(K:ℝ))) :
    Sturdy G K (P.part x) (P.part y) := by
  have a := P.part_mem.mpr (mem_univ x)
  have b := P.part_mem.mpr (mem_univ y)
  have u := P.mem_part (mem_univ x)
  have v := P.mem_part (mem_univ y)
  have n : P.part x ≠ P.part y := fun eq =>
    i (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨P.part x,a,
      mem_offDiag.mpr ⟨u,eq.symm ▸ v,e.ne⟩⟩)))
  apply adequate (tolerance_bound kp) kp _ _ rfl
  · by_contra no
    exact i (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
      ⟨(P.part x,P.part y),(P.mk_mem_nonUniforms G).mpr ⟨a,b,n,no⟩,
        mem_product.mpr ⟨u,v⟩⟩)))
  exact le_of_not_gt fun no => i (mem_union_right _ (mem_biUnion.mpr
    ⟨(P.part x,P.part y),(P.mk_mem_sparsePairs G _ _ _).mpr ⟨a,b,n,no⟩,
      (G.mem_interedges_iff).mpr ⟨u,v,e⟩⟩))

lemma ample (p : P.IsEquipartition) (large : P.parts.card ≤ L) (x : α) :
    Fintype.card α ≤ 2*L*(P.part x).card := by
  have e := P.part_mem.mpr (mem_univ x)
  have g : 0 < (P.part x).card := card_pos.mpr ⟨x,P.mem_part (mem_univ x)⟩
  have h : 0 < P.parts.card := card_pos.mpr ⟨_,e⟩
  have k := Nat.lt_mul_div_succ (univ : Finset α).card h
  have t := p.average_le_card_part e
  rw [card_univ] at t k
  refine k.le.trans ?_
  rw [mul_comm 2,mul_assoc]
  exact Nat.mul_le_mul large (by omega)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.adequate
#print axioms OrchardRoots.Frame.retained
#print axioms OrchardRoots.Frame.ample
