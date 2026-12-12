import DenseCorners

/-!
# Six dense pairs give many ordered four-cliques
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {G : SimpleGraph α} {K L R M : ℕ}
    {U V W Z A B X Y : Finset α} {x y z w : α}

def Complete (G : SimpleGraph α) (x y z w : α) :=
  G.Adj x y ∧ G.Adj x z ∧ G.Adj x w ∧ G.Adj y z ∧ G.Adj y w ∧ G.Adj z w

def quartets (G : SimpleGraph α) (U V W Z : Finset α) :=
  (U ×ˢ V ×ˢ W ×ˢ Z).filter fun e => Complete G e.1 e.2.1 e.2.2.1 e.2.2.2

lemma blocks {β : Type} {A : Finset α} {B : Finset β} {n r : ℕ} {f : α → β → Prop}
    (step : ∀ x ∈ A, n ≤ r*(B.filter (f x)).card) :
    A.card*n ≤ r*((A ×ˢ B).filter fun u => f u.1 u.2).card := by
  have i := sum_le_sum step
  rw [sum_const,smul_eq_mul,←mul_sum] at i
  rw [card_filter,sum_product]
  exact i.trans_eq (congrArg (r * ·) (sum_congr rfl fun _ _ => card_filter ..))

lemma lift_blocks {β : Type} {A F : Finset α} {B : Finset β} {n r : ℕ} {f : α → β → Prop}
    (s : F ⊆ A) (m : A.card ≤ 2*F.card)
    (step : ∀ x ∈ F, n ≤ r*(B.filter (f x)).card) :
    A.card*n ≤ (2*r)*((A ×ˢ B).filter fun u => f u.1 u.2).card := by
  calc
    _ ≤ 2*F.card*n := Nat.mul_le_mul_right _ m
    _ = 2*(F.card*n) := mul_assoc ..
    _ ≤ _ := (Nat.mul_le_mul_left 2 (blocks step)).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card
        (filter_subset_filter _ (product_subset_product s Subset.rfl)))))

lemma close_pair (g : Sturdy G K W Z) (e : G.Adj x y)
    (l : W.card ≤ K^2*(fan G (fan G W x) y).card)
    (r : Z.card ≤ K^2*(fan G (fan G Z x) y).card) :
    W.card*Z.card ≤ K^5*((W ×ˢ Z).filter fun q => Complete G x y q.1 q.2).card := by
  let A := fan G (fan G W x) y
  let B := fan G (fan G Z x) y
  have p : A ⊆ W := (filter_subset ..).trans (filter_subset ..)
  have q : B ⊆ Z := (filter_subset ..).trans (filter_subset ..)
  have s := g A p B q (by rw [mul_assoc];exact l.trans (Nat.le_mul_of_pos_left _ (by decide)))
    (by rw [mul_assoc];exact r.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have sub : G.interedges A B ⊆ (W ×ˢ Z).filter fun z => Complete G x y z.1 z.2 := by
    intro i j
    obtain ⟨u,v,adj⟩ := (G.mem_interedges_iff).mp j
    obtain ⟨a,b⟩ := mem_filter.mp u
    obtain ⟨c,d⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨mem_product.mpr ⟨p u,q v⟩,e,
      (mem_filter.mp a).2,(mem_filter.mp c).2,b,d,adj⟩
  refine (Nat.mul_le_mul l r).trans ?_
  rw [mul_mul_mul_comm]
  exact (Nat.mul_le_mul_left _ (s.trans (Nat.mul_le_mul_left _ (card_le_card sub)))).trans_eq
    (by ring)

theorem quartets_count (kp : 0 < K)
    (uv : Sturdy G K U V) (uw : Sturdy G K U W) (uz : Sturdy G K U Z)
    (vw : Sturdy G K V W) (vz : Sturdy G K V Z) (wz : Sturdy G K W Z) :
    U.card*(V.card*(W.card*Z.card)) ≤ (2*(K*(2*K^5)))*(quartets G U V W Z).card := by
  obtain ⟨E,ea,mb,step⟩ := uv.three uw uz kp
  refine lift_blocks (f := fun x (p : α × α × α) => Complete G x p.1 p.2.1 p.2.2)
    ea mb ?_
  intro x i
  obtain ⟨a,b,c⟩ := step x i
  obtain ⟨F,fs,d,f⟩ := vw.two vz kp (filter_subset ..) (filter_subset ..) (filter_subset ..) a b c
  have u := lift_blocks (B := W ×ˢ Z) (f := fun y (p : α × α) => Complete G x y p.1 p.2)
    fs (by omega) (fun y i => close_pair wz (mem_filter.mp (fs i)).2
      (by rw [sq,mul_assoc];exact b.trans (Nat.mul_le_mul_left _ (f _ i).1))
      (by rw [sq,mul_assoc];exact c.trans (Nat.mul_le_mul_left _ (f _ i).2)))
  refine (Nat.mul_le_mul_right _ a).trans ?_
  rw [mul_assoc,mul_assoc K]
  exact Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _ (card_le_card
    (filter_subset_filter _ (product_subset_product (filter_subset ..) Subset.rfl)))))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.blocks
#print axioms OrchardRoots.Frame.close_pair
#print axioms OrchardRoots.Frame.quartets_count
