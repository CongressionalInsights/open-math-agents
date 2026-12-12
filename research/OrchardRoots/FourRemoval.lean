import LargeParts

/-!
# Four-clique removal for indexed ordered pairs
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

/-- No set of fewer than N²/C ordered pairs meets every complete four-tuple
in one of the six forward positions. -/
def Packed (G : SimpleGraph α) (C : ℕ) : Prop :=
  ∀ S : Finset (α × α), C*S.card < (Fintype.card α)^2 →
  ∃ x y z w : α, Complete G x y z w ∧
    (x,y) ∉ S ∧ (x,z) ∉ S ∧ (x,w) ∉ S ∧ (y,z) ∉ S ∧ (y,w) ∉ S ∧ (z,w) ∉ S

def full (G : SimpleGraph α) := quartets G univ univ univ univ

lemma part_subset (G : SimpleGraph α) (U V W Z : Finset α) :
    quartets G U V W Z ⊆ full G := by
  intro q i
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩⟩,(mem_filter.mp i).2⟩

theorem four_removal (C : ℕ) (cp : 0 < C) :
    ∃ H : ℕ, 0 < H ∧ ∀ {α : Type} [Fintype α] (G : SimpleGraph α), Packed G C →
      (Fintype.card α)^4 ≤ H*(full G).card := by
  obtain ⟨K,M,kp,mp,k⟩ := large_parts C cp
  let H := M^4*(2*(K*(2*K^5)))
  refine ⟨H + (4*K)^4,by unfold H;positivity,?_⟩
  intro α _ G hd
  let n := Fintype.card α
  rcases le_total (4*K) n with p|p
  · obtain ⟨F,S,r,t,u⟩ := k G p
    obtain ⟨x,y,z,w,⟨a,b,c,d,e,f⟩,l₁,l₂,l₃,l₄,l₅,l₆⟩ := hd S r
    have j := quartets_count kp (u _ _ a l₁) (u _ _ b l₂) (u _ _ c l₃)
      (u _ _ d l₄) (u _ _ e l₅) (u _ _ f l₆)
    refine le_trans ?_ (Nat.mul_le_mul_right (full G).card (Nat.le_add_right ..))
    calc
      n^4 = n*(n*(n*n)) := by ring
      _ ≤ _ := Nat.mul_le_mul (t x) (Nat.mul_le_mul (t y) (Nat.mul_le_mul (t z) (t w)))
      _ = M^4*((F x).card*((F y).card*((F z).card*(F w).card))) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (j.trans (Nat.mul_le_mul_left _ (card_le_card
        (part_subset ..))))).trans_eq (by unfold H;ring)
  by_cases z : n = 0
  · change n^4 ≤ _
    simp [z]
  have rr : C*(∅ : Finset (α × α)).card < n^2 := by rw [card_empty,mul_zero];positivity
  obtain ⟨x,y,z,w,s,_⟩ := hd ∅ rr
  have e : 0 < (full G).card :=
    card_pos.mpr ⟨(x,y,z,w),mem_filter.mpr ⟨by simp,s⟩⟩
  exact (Nat.pow_le_pow_left p 4).trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ e))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.four_removal
