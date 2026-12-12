import FirstExit

/-!
# Linear total cost of stopping paths between any given set of terminals
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}


def Hits (G : Roads α) (F A : Finset α) (k : ℕ) (D : α → Finset α) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ H ⊆ F, H.card ≤ k → G.path x y H →
    ∃ z ∈ D x, z ≠ x ∧ z ∈ H

def cap : ℕ → ℕ
  | 0 => 0
  | k + 1 => 12 + cap k * (1 + 3*(k+1))

theorem blockers (sp : Sparse G F) (k : ℕ) (a : A ⊆ F) :
    ∃ D, Hits G F A k D ∧ ∑ x ∈ A, (D x).card ≤ cap k*A.card := by
  induction k generalizing A with
  | zero =>
    refine ⟨fun _ => ∅,?_,by simp⟩
    intro x _ y _ _ H _ l p
    exact ((card_pos.mpr (show H.Nonempty from ⟨x,G.start p⟩)).not_ge l).elim
  | succ k ih =>
    obtain ⟨P,ok,best⟩ := pack G F A (k+1)
    let X := A ∪ P.biUnion Arc.seen
    have ax : A ⊆ X := subset_union_left
    have xf : X ⊆ F := by
      intro z ez
      rcases mem_union.mp ez with e|e
      · exact a e
      obtain ⟨p,i,j⟩ := mem_biUnion.mp e
      exact (ok.valid _ i).all j
    obtain ⟨D,hit,amt⟩ := ih xf
    refine ⟨fun x => neighbors P x ∪ D x,?_,?_⟩
    · intro x xa y ya ne H hf small path
      obtain ⟨t,L,lh,l⟩ := Roads.first path hf small xa ya ne
      rcases best _ l with e|e
      · obtain ⟨q,j,eq⟩ := e
        have t1 : x ∈ q.pair := by rw [←eq]; exact mem_insert_self ..
        have t2 : t ∈ q.pair := by rw [←eq]; exact mem_insert_of_mem (mem_singleton_self _)
        exact ⟨t,mem_union_left _ (neighbor_mem j t1 t2),l.diff.symm,lh (G.finish l.route)⟩
      obtain ⟨q,eq,z,j,m,n⟩ := e
      have zx : z ∈ X := mem_union_right _ (mem_biUnion.mpr ⟨q,eq,m⟩)
      have zz : z ≠ t := fun b => n (b.symm ▸ l.last)
      obtain ⟨B,bl,u,r⟩ := G.cut l.route j zz
      have low : B.card < L.card := card_lt_card ⟨bl,fun d => u (d (G.finish l.route))⟩
      have ll : L.card ≤ k+1 := l.short
      obtain ⟨b,bd,d,w⟩ := hit _ (ax xa) _ zx (fun g => n (g ▸ xa))
        B ((bl.trans lh).trans hf) (by omega) r
      exact ⟨b,mem_union_right _ bd,d,lh (bl w)⟩
    have pc := sp a ok
    have nx : X.card ≤ (1+3*(k+1))*A.card := by
      refine (card_union_le ..).trans (le_trans (Nat.add_le_add le_rfl
        (card_biUnion_le_card_mul _ _ (k+1) fun p e => (ok.valid p e).short)) ?_)
      exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ pc)).trans_eq (by ring)
    have h1 := (neighbor_cost P A).trans (Nat.mul_le_mul_right 4 pc)
    have h2 : ∑ x ∈ A, (D x).card ≤ cap k*((1+3*(k+1))*A.card) :=
      (sum_le_sum_of_subset ax).trans (amt.trans (Nat.mul_le_mul_left _ nx))
    refine (sum_le_sum fun x (_ : x ∈ A) => card_union_le (neighbors P x) (D x)).trans ?_
    rw [sum_add_distrib]
    exact (Nat.add_le_add h1 h2).trans_eq (by rw [cap]; ring)

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.blockers
