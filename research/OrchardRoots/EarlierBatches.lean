import PackCenters

/-!
# Lifting a whole group of nearby predecessors to one common later line
-/

namespace OrchardRoots.Grouping
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {P : α → β} {R : α → ℕ} {A B U V : Finset α}
    {a b p q : α} {m d g C h f : ℕ}

variable {S : α → Finset α} {G : α → α → Prop} {k j n : ℕ}


def Cluster (P : α → β) (R : α → ℕ) (G : α → α → Prop) (j m : ℕ) (U : Finset α) :=
  (∀ p ∈ U, ∀ q ∈ U, Close P R m p q) ∧
  ∀ p ∈ U, ∀ q ∈ U, R q < R p → R q + j ≤ R p ∧ G p q

def Feeds (P : α → β) (R : α → ℕ) (G : α → α → Prop)
    (j m : ℕ) (S : α → Finset α) (V : Finset α) :=
  ∀ p ∈ V, ∀ a ∈ S p, P a = P p ∧ R a + j ≤ R p ∧ R p < R a + m ∧ G p a

lemma Feeds.center (s : Feeds P R G j m S V) (v : Apart P R (2*m) V)
    (ep : p ∈ V) (eq : q ∈ V) (ea : a ∈ S p) (eb : b ∈ S q)
    (close : Close P R m a b) :
    p = q := by
  obtain ⟨w,i,l,_⟩ := s _ ep _ ea
  obtain ⟨z,t,u,_⟩ := s _ eq _ eb
  obtain ⟨c,g,h⟩ := close
  exact v _ ep _ eq ⟨w.symm.trans (c.trans z),by omega,by omega⟩

lemma Feeds.disjoint (s : Feeds P R G j m S V) (v : Apart P R (2*m) V)
    (mp : 0 < m) : Set.PairwiseDisjoint (↑V) S := by
  intro p ep q eq ne
  exact disjoint_left.mpr fun _ i l => ne (s.center v ep eq i l
    ⟨rfl,Nat.lt_add_of_pos_right mp,Nat.lt_add_of_pos_right mp⟩)

lemma Cluster.later (c : Cluster P R G j d U) (e : U.Nonempty)
    (s : Feeds P R G j m S V) (v : Apart P R (2*m) V)
    (sm : d ≤ m) (jp : 0 < j) (sub : U ⊆ V.biUnion S) :
    ∃ p ∈ V, p ∉ U ∧ Cluster P R G j m (insert p U) := by
  obtain ⟨a,ea⟩ := e
  obtain ⟨p,ep,i⟩ := mem_biUnion.mp (sub ea)
  have also (q) (eq : q ∈ U) : q ∈ S p := by
    obtain ⟨b,eb,l⟩ := mem_biUnion.mp (sub eq)
    obtain ⟨z,g,h⟩ := c.1 _ ea _ eq
    have pb := s.center v ep eb i l ⟨z,by omega,by omega⟩
    exact pb.symm ▸ l
  have no : p ∉ U := by
    intro e
    have t := (s _ ep _ (also _ e)).2.1
    omega
  have mp : 0 < m := by
    have t := (c.1 _ ea _ ea).2.1
    omega
  have cl (q) (eq : q ∈ U) : Close P R m q p := by
    obtain ⟨a,b,d,_⟩ := s _ ep _ (also _ eq)
    exact ⟨a,by omega,d⟩
  refine ⟨p,ep,no,?_,?_⟩
  · intro b hb q hq
    rcases mem_insert.mp hb with rfl|t <;> rcases mem_insert.mp hq with rfl|u
    · exact ⟨rfl,by omega,by omega⟩
    · exact (cl _ u).flip
    · exact cl _ t
    obtain ⟨z,g,h⟩ := c.1 _ t _ u
    exact ⟨z,by omega,by omega⟩
  intro b hb q hq lt
  rcases mem_insert.mp hb with rfl|t <;> rcases mem_insert.mp hq with rfl|u
  · exact (lt_irrefl _ lt).elim
  · obtain ⟨_,x,_,y⟩ := s _ ep _ (also _ u)
    exact ⟨x,y⟩
  · have g := (s _ ep _ (also _ t)).2.1
    omega
  exact c.2 _ t _ u lt

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.Feeds.disjoint
#print axioms OrchardRoots.Grouping.Cluster.later
