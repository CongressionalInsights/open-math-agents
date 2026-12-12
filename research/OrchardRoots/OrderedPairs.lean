import Green

/-!
# Finite Ramsey selection with the later member of each pair first
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

variable {I : Type} {D U : Finset I} {R : I → I → Prop} {a b : ℕ} {v : I → ℝ}

def Block (D : Finset I) (v : I → ℝ) (a : ℕ) (R : I → I → Prop) :=
  ∃ V ⊆ D, a ≤ V.card ∧ ∀ i ∈ V, ∀ j ∈ V, v j < v i → R i j

lemma Block.retain (h : Block U v a R) (sub : U ⊆ D) : Block D v a R := by
  obtain ⟨V,vh,k,r⟩ := h
  exact ⟨V,vh.trans sub,k,r⟩

lemma Block.add (h : Block U v a R) (u : U ⊆ D)
    {i : I} (ic : i ∈ D) (out : i ∉ U) (top : ∀ j ∈ D, v j ≤ v i)
    (p : ∀ j ∈ U, R i j) : Block D v (a+1) R := by
  obtain ⟨V,vs,n,g⟩ := h
  refine ⟨insert i V,insert_subset ic (vs.trans u),?_,?_⟩
  · rw [card_insert_of_notMem (fun x => out (vs x))]
    omega
  intro l hl j hj e
  have m : l ∈ D := insert_subset ic (vs.trans u) hl
  have hv := (mem_insert.mp hj).resolve_left (fun w => (top _ m).not_gt (by rwa [w] at e))
  rcases mem_insert.mp hl with rfl|k
  · exact p j (vs hv)
  exact g l k j hv e

theorem pair_choice (a b : ℕ) :
    ∃ K : ℕ, ∀ {I : Type} {D : Finset I} (v : I → ℝ) (R : I → I → Prop), K ≤ D.card →
      Block D v a R ∨ Block D v b (fun i j => ¬ R i j) := by
  induction a generalizing b with
  | zero =>
    refine ⟨0,fun _ _ _ => Or.inl ⟨∅,empty_subset _,by simp⟩⟩
  | succ a ih =>
    induction b with
    | zero =>
      refine ⟨0,fun _ _ _ => Or.inr ⟨∅,empty_subset _,by simp⟩⟩
    | succ b bh =>
      obtain ⟨K,p⟩ := ih (b+1)
      obtain ⟨M,q⟩ := bh
      refine ⟨K+M+1,?_⟩
      intro I D v R n
      obtain ⟨i,hi,top⟩ := D.exists_max_image v (card_pos.mp (by omega))
      let W := D.erase i
      have w : W.card = D.card - 1 := card_erase_of_mem hi
      have m := card_filter_add_card_filter_not (s := W) (fun j => R i j)
      by_cases z : K ≤ (W.filter fun j => R i j).card
      · have sub : (W.filter fun j => R i j) ⊆ D :=
          (filter_subset ..).trans (erase_subset ..)
        rcases p v R z with h|h
        · exact Or.inl (h.add sub hi (by simp [W]) top (fun _ h => (mem_filter.mp h).2))
        exact Or.inr (h.retain sub)
      have t : M ≤ (W.filter fun j => ¬ R i j).card := by omega
      have sub : (W.filter fun j => ¬ R i j) ⊆ D :=
        (filter_subset ..).trans (erase_subset ..)
      rcases q v R t with h|h
      · exact Or.inl (h.retain sub)
      exact Or.inr (h.add sub hi (by simp [W]) top (fun _ h => (mem_filter.mp h).2))

theorem tri_choice (a b : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ {I : Type} {D : Finset I} (v : I → ℝ) (P Q : I → I → Prop),
      K ≤ D.card → Block D v a (fun i j => ¬ P i j) ∨
        Block D v a (fun i j => ¬ Q i j) ∨ Block D v b (fun i j => P i j ∧ Q i j) := by
  obtain ⟨M,m⟩ := pair_choice b a
  obtain ⟨K,k⟩ := pair_choice M a
  refine ⟨K+1,by omega,?_⟩
  intro I D v P Q n
  rcases k v P (Nat.le_of_succ_le n) with ⟨V,h,s,p⟩|r
  · rcases m v Q s with ⟨W,w,t,q⟩|r
    · exact Or.inr (Or.inr ⟨W,w.trans h,t,fun i hi j hj e =>
        ⟨p i (w hi) j (w hj) e,q i hi j hj e⟩⟩)
    exact Or.inr (Or.inl (r.retain h))
  exact Or.inl r

end
end OrchardRoots.History

#print axioms OrchardRoots.History.pair_choice
#print axioms OrchardRoots.History.tri_choice
