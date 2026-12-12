import Mathlib

/-!
# Keeping common neighbors in a dense regular pair
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {G : SimpleGraph α} {K L R M : ℕ}
    {U V W Z A B X Y : Finset α} {x y z w : α}

def fan (G : SimpleGraph α) (V : Finset α) (x : α) := V.filter (G.Adj x)

def thin (G : SimpleGraph α) (K : ℕ) (A B : Finset α) :=
  A.filter fun x => K*(fan G B x).card < B.card

def volume (G : SimpleGraph α) (A B : Finset α) := (G.interedges A B).card

def Sturdy (G : SimpleGraph α) (K : ℕ) (U V : Finset α) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ V, U.card ≤ 8*K^2*A.card → V.card ≤ 8*K^2*B.card →
    A.card*B.card ≤ K*volume G A B

lemma volume_sum (G : SimpleGraph α) (A B : Finset α) :
    volume G A B = ∑ x ∈ A, (fan G B x).card := by
  change ((A ×ˢ B).filter fun e => G.Adj e.1 e.2).card = _
  rw [card_filter,sum_product]
  exact sum_congr rfl fun _ _ => (card_filter ..).symm

lemma Sturdy.few (h : Sturdy G K U V) (kp : 0 < K) (a : A ⊆ U) (b : B ⊆ V)
    (la : U.card ≤ K*A.card) (lb : V.card ≤ K*B.card) :
    8*(thin G K A B).card ≤ A.card := by
  let W := thin G K A B
  by_contra! large
  have w : U.card ≤ 8*K^2*W.card := by
    calc
      _ ≤ K*A.card := la
      _ ≤ K*(8*W.card) := Nat.mul_le_mul_left _ large.le
      _ = 8*K*W.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
  have v : V.card ≤ 8*K^2*B.card :=
    lb.trans (Nat.mul_le_mul_right _ (by nlinarith))
  have p := h W ((filter_subset ..).trans a) B b w v
  rw [volume_sum,mul_sum] at p
  have ne : W.Nonempty := card_pos.mp (by change A.card < 8*W.card at large;omega)
  have i : ∑ x ∈ W, K*(fan G B x).card < ∑ _ ∈ W, B.card :=
    sum_lt_sum_of_nonempty ne fun _ e => (mem_filter.mp e).2
  rw [sum_const,smul_eq_mul] at i
  exact i.not_ge p

lemma Sturdy.two (g : Sturdy G K U V) (h : Sturdy G K U W) (kp : 0 < K)
    (a : A ⊆ U) (b : B ⊆ V) (z : Z ⊆ W) (la : U.card ≤ K*A.card)
    (lb : V.card ≤ K*B.card) (lz : W.card ≤ K*Z.card) :
    ∃ E ⊆ A, 2*A.card ≤ 3*E.card ∧ ∀ x ∈ E,
      B.card ≤ K*(fan G B x).card ∧ Z.card ≤ K*(fan G Z x).card := by
  let X := thin G K A B
  let Y := thin G K A Z
  have p : 8*X.card ≤ A.card := g.few kp a b la lb
  have q : 8*Y.card ≤ A.card := h.few kp a z la lz
  have r := card_union_le X Y
  have s := card_le_card_sdiff_add_card (s := A) (t := X ∪ Y)
  refine ⟨A \ (X ∪ Y),sdiff_subset,by omega,?_⟩
  intro x e
  obtain ⟨i,j⟩ := mem_sdiff.mp e
  exact ⟨le_of_not_gt fun u => j (mem_union_left _ (mem_filter.mpr ⟨i,u⟩)),
    le_of_not_gt fun u => j (mem_union_right _ (mem_filter.mpr ⟨i,u⟩))⟩

lemma Sturdy.three (g : Sturdy G K U V) (h : Sturdy G K U W)
    (p : Sturdy G K U Z) (kp : 0 < K) :
    ∃ E ⊆ U, U.card ≤ 2*E.card ∧ ∀ x ∈ E, V.card ≤ K*(fan G V x).card ∧
      W.card ≤ K*(fan G W x).card ∧ Z.card ≤ K*(fan G Z x).card := by
  obtain ⟨F,t,r,l⟩ := g.two h kp Subset.rfl Subset.rfl Subset.rfl
    (Nat.le_mul_of_pos_left _ kp) (Nat.le_mul_of_pos_left _ kp) (Nat.le_mul_of_pos_left _ kp)
  let X := thin G K U Z
  have a : 8*X.card ≤ U.card :=
    p.few kp Subset.rfl Subset.rfl (Nat.le_mul_of_pos_left _ kp) (Nat.le_mul_of_pos_left _ kp)
  have b := card_le_card_sdiff_add_card (s := F) (t := X)
  refine ⟨F \ X,sdiff_subset.trans t,by omega,?_⟩
  intro x e
  obtain ⟨i,j⟩ := mem_sdiff.mp e
  exact ⟨(l _ i).1,(l _ i).2,le_of_not_gt fun u => j (mem_filter.mpr ⟨t i,u⟩)⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.Sturdy.few
#print axioms OrchardRoots.Frame.Sturdy.three
