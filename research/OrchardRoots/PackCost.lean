import EarlierBatches

/-!
# A positive fraction of predecessors with separated centers, uniformly in the scale
-/

namespace OrchardRoots.Grouping
open Finset
open scoped Classical
noncomputable section

variable {α β : Type} {P : α → β} {R : α → ℕ} {A B U V : Finset α}
    {a b p q : α} {m d g C h f : ℕ}

variable {S : α → Finset α} {G : α → α → Prop} {k j n : ℕ}


def tax (C f h : ℕ) := C*4*f*h

lemma Feeds.many (s : Feeds P R G j m S V) (v : Apart P R (2*m) V)
    (mp : 0 < m) (big : ∀ p ∈ V, g ≤ h*(S p).card) :
    g*V.card ≤ h*(V.biUnion S).card := by
  rw [card_biUnion (s.disjoint v mp),mul_sum,mul_comm g,←smul_eq_mul,←sum_const]
  exact sum_le_sum big

lemma pack_cost (mp : 0 < m) (gp : 0 < g) (eq : m = f*g)
    (s : Feeds P R G j m S V) (v : Apart P R (2*m) V)
    (big : ∀ p ∈ V, g ≤ h*(S p).card)
    (cost : B.card ≤ V.card*(2*(2*m))) (mass : n^2 ≤ C*B.card) :
    n^2 ≤ tax C f h * (V.biUnion S).card := by
  have d := s.many v mp big
  apply Nat.le_of_mul_le_mul_left _ gp
  calc
    g*n^2 ≤ g*(C*(V.card*(2*(2*m)))) :=
      Nat.mul_le_mul_left _ (mass.trans (Nat.mul_le_mul_left _ cost))
    _ = (g*C*4*f)*(g*V.card) := by rw [eq];ring
    _ ≤ (g*C*4*f)*(h*(V.biUnion S).card) := Nat.mul_le_mul_left _ d
    _ = _ := by unfold tax;ring

/-- A lifting step that preserves positive density. The new denominator is
independent of the width and of the number of predecessors required. -/
theorem packed (i : Unique A P R) (ba : B ⊆ A) (mp : 0 < m)
    (gp : 0 < g) (eq : m = f*g) (feed : Feeds P R G j m S B)
    (big : ∀ p ∈ B, g ≤ h*(S p).card) (inside : ∀ p ∈ B, S p ⊆ A)
    (mass : n^2 ≤ C*B.card) (jp : 0 < j) :
    ∃ W ⊆ A, n^2 ≤ tax C f h * W.card ∧
      ∀ (d : ℕ), d ≤ m → ∀ U ⊆ W, U.Nonempty → Cluster P R G j d U →
        ∃ p ∈ A, p ∉ U ∧ Cluster P R G j m (insert p U) := by
  obtain ⟨V,vb,v,c⟩ := pack i ba (2*m) (by positivity)
  have s : Feeds P R G j m S V := fun _ l => feed _ (vb l)
  have wa : V.biUnion S ⊆ A := by
    intro p ep
    obtain ⟨a,e,h⟩ := mem_biUnion.mp ep
    exact inside _ (vb e) h
  refine ⟨_,wa,pack_cost mp gp eq s v (fun _ e => big _ (vb e)) c mass,?_⟩
  intro d sm U uw e z
  obtain ⟨p,t,r,b⟩ := z.later e s v sm jp uw
  exact ⟨p,ba (vb t),r,b⟩

end
end OrchardRoots.Grouping

#print axioms OrchardRoots.Grouping.pack_cost
#print axioms OrchardRoots.Grouping.packed
