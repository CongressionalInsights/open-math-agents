import RetainedPairs

/-!
# A common partition after discarding few ordered pairs
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {G : SimpleGraph α} {K L R M : ℕ}
    {U V W Z A B X Y : Finset α} {x y z w : α}
open SzemerediRegularity
variable {δ ε : ℝ}
variable [Fintype α] {P : Finpartition (univ : Finset α)} {C : ℕ}

lemma excluded_card [Nonempty α] (kp : 0 < K) (p : P.IsEquipartition)
    (g : P.IsUniform G (tolerance K)) (size : 4*K ≤ P.parts.card) :
    K*(excluded P G (tolerance K) (2/(K:ℝ))).card < 16*(Fintype.card α)^2 := by
  let ε := tolerance K
  have ep : 0 < ε := by unfold ε tolerance;positivity
  have lp : 0 < (K:ℝ) := by positivity
  have m : 4/((1:ℝ)/K) ≤ P.parts.card := by
    rw [div_div_eq_mul_div,div_one]
    exact_mod_cast size
  have a := p.sum_nonUniforms_lt univ_nonempty ep g
  have b := Finpartition.IsEquipartition.card_biUnion_offDiag_le (by positivity) p m
  have c := p.card_interedges_sparsePairs_le (G := G) (ε := (2:ℝ)/K) (by positivity)
  let X := (P.nonUniforms G ε).biUnion fun (U,V) => U ×ˢ V
  let Y := P.parts.biUnion offDiag
  let Z := (P.sparsePairs G (2/(K:ℝ))).biUnion fun (U,V) => G.interedges U V
  have small : ((X ∪ Y ∪ Z).card : ℝ) < 16*(Fintype.card α:ℝ)^2/K := by
    have t : ((X ∪ Y ∪ Z).card : ℝ) ≤ X.card + (Y.card:ℝ) + Z.card := by
      exact_mod_cast ((card_union_le (X ∪ Y) Z).trans (Nat.add_le_add_right (card_union_le X Y) _))
    rw [card_univ] at a b c
    refine t.trans_lt ((add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le a b) c).trans_le ?_)
    have e : ε ≤ 1/(K:ℝ) := tolerance_bound kp
    calc
      _ ≤ 4 * (1/(K:ℝ)) * (Fintype.card α:ℝ)^2 +
          1/(K:ℝ)/2*(Fintype.card α:ℝ)^2 + 4*(2/(K:ℝ))*(Fintype.card α:ℝ)^2 := by
        gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [sq_nonneg (Fintype.card α:ℝ)]
  have i := (lt_div_iff₀' lp).mp small
  exact_mod_cast i

theorem large_parts (C : ℕ) (cp : 0 < C) :
    ∃ K M : ℕ, 0 < K ∧ 0 < M ∧ ∀ {α : Type} [Fintype α] (G : SimpleGraph α),
    4*K ≤ Fintype.card α → ∃ F : α → Finset α, ∃ S : Finset (α × α),
      C*S.card < (Fintype.card α)^2 ∧
      (∀ x, Fintype.card α ≤ M*(F x).card) ∧
      ∀ x y, G.Adj x y → (x,y) ∉ S → Sturdy G K (F x) (F y) := by
  let K := 16*C
  have kp : 0 < K := by unfold K;positivity
  let L := bound (tolerance K) (4*K)
  refine ⟨K,2*L+1,kp,by omega,?_⟩
  intro α _ G n
  have : Nonempty α := Fintype.card_pos_iff.mp ((by positivity : 0 < 4*K).trans_le n)
  obtain ⟨P,p,m,r,g⟩ := szemeredi_regularity G
    (show 0 < tolerance K by unfold tolerance;positivity) n
  refine ⟨P.part,excluded P G (tolerance K) (2/(K:ℝ)),?_,
    fun x => (ample p r x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
    fun _ _ => retained kp⟩
  have a := excluded_card kp p g m
  unfold K at a
  rw [mul_assoc 16] at a
  exact lt_of_mul_lt_mul_left a (by decide)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.excluded_card
#print axioms OrchardRoots.Frame.large_parts
