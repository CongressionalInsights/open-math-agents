import PathBlockers

/-!
# Choosing an order with uniformly bounded stopping sets
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}


structure Order (G : Roads α) (F A : Finset α) (k : ℕ)
    (r : α → ℕ) (D : α → Finset α) : Prop where
  small : ∀ x ∈ A, (D x).card ≤ cap k
  rank : ∀ x ∈ A, r x < A.card
  hit : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r y ≤ r x →
    ∀ H ⊆ F, H.card ≤ k → G.path x y H → ∃ z ∈ D x, z ≠ x ∧ z ∈ H

lemma cheap (sp : Sparse G F) (k : ℕ) (a : A ⊆ F) (e : A.Nonempty) :
    ∃ x ∈ A, ∃ D, Hits G F A k D ∧ (D x).card ≤ cap k := by
  obtain ⟨D,h,b⟩ := blockers sp k a
  obtain ⟨x,i,w⟩ := exists_min_image A (fun z => (D z).card) e
  refine ⟨x,i,D,h,Nat.le_of_mul_le_mul_right ?_ (card_pos.mpr e)⟩
  rw [mul_comm,← smul_eq_mul,←sum_const]
  exact (sum_le_sum w).trans b

theorem ordering (sp : Sparse G F) (k : ℕ) (a : A ⊆ F) :
    ∃ r D, Order G F A k r D := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|e
    · subst A
      exact ⟨fun _ => 0,fun _ => ∅,by constructor <;> simp⟩
    obtain ⟨x,i,D,h,b⟩ := cheap sp k a e
    let V := A.erase x
    have sub : V ⊂ A := erase_ssubset i
    obtain ⟨f,B,p⟩ := ih V sub (sub.1.trans a)
    let r := fun z => if z = x then V.card else f z
    let L := fun z => if z = x then D z else B z
    have old (z) (j : z ∈ A) (l : z ≠ x) :
        z ∈ V ∧ r z = f z ∧ L z = B z :=
      ⟨mem_erase.mpr ⟨l,j⟩,if_neg l,if_neg l⟩
    refine ⟨r,L,?_,?_,?_⟩
    · intro z j
      by_cases c : z = x
      · simpa [L,c] using b
      rw [(old z j c).2.2]
      exact p.small _ (old z j c).1
    · intro z j
      have lt := card_lt_card sub
      by_cases c : z = x
      · simpa [r,c] using lt
      rw [(old z j c).2.1]
      exact (p.rank _ (old z j c).1).trans lt
    intro u ju y jy ne le H hf lo path
    by_cases c : u = x
    · rw [show L u = D u from if_pos c]
      exact h _ ju _ jy ne _ hf lo path
    obtain ⟨j,rf,lb⟩ := old u ju c
    have cy : y ≠ x := by
      intro eq
      rw [show r y = V.card from if_pos eq,rf] at le
      exact (p.rank _ j).not_ge le
    obtain ⟨a,g,_⟩ := old y jy cy
    rw [rf,g] at le
    rw [lb]
    exact p.hit _ j _ a ne le _ hf lo path

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.ordering
