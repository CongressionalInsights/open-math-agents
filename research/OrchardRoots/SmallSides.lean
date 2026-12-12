import ShallowEnds
import WireSigns

/-!
# Few crossings belong to a rare side of any reference line
-/

namespace OrchardRoots.Depth
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Zone.Wires

variable {α β γ : Type} {A B : Finset α} {T U V : Finset β} {R : Finset γ}
  {f : Wires α} {g : Wires γ} {x y : β → α} {v h : β → ℝ}
  {p q : α} {i j : β} {a b c : γ} {k m n d D : ℕ} {w s t z : ℝ}
  {P : ℝ → ℝ → Prop}
open scoped symmDiff
open Belt (region)
variable {S X Y Z : Finset α}


def invert (f : Wires α) : Wires α where
  offset p := -f.offset p
  speed p := -f.speed p

@[simp] lemma invert_value (f : Wires α) (p : α) (s : ℝ) :
    (invert f).value p s = -f.value p s := by
  simp [value,invert,add_comm]

lemma Events.neg (e : Events f A T x y v h) :
    Events (invert f) A T x y v (fun i => -h i) := by
  refine ⟨fun i a => ⟨(e.1 _ a).1,?_⟩, fun i a => ⟨(e.2.1 _ a).1,?_⟩,e.2.2⟩
  · rw [invert_value,(e.1 _ a).2]
  rw [invert_value,(e.2.1 _ a).2]

lemma strict : Up (· < ·) :=
  ⟨fun h l => h.trans_le l, fun a b => by linarith⟩

lemma weak : Up (· ≤ ·) :=
  ⟨fun h l => h.trans l, fun a b => by linarith⟩

def dev (f : Wires α) (S X : Finset α) (v h : β → ℝ) (i : β) :=
  region f S (v i) (h i) ∆ X

theorem few_deviations (e : Events f A T x y v h) (xs : X ⊆ S) (ys : Y ⊆ S)
    (few : ∀ p ∈ Y, (T.filter fun i => p ∈ dev f S X v h i).card ≤ k) (m : ℕ) :
    m*(T.filter fun i => ∃ p ∈ Y, p ∈ dev f S X v h i).card ≤
      8*A.card*m^2 + 4*A.card*k := by
  let L := T.filter (reaches f (Y \ X) (· < ·) v h)
  let H := T.filter (reaches (invert f) (Y ∩ X) (· ≤ ·) v (fun i => - h i))
  have l : m*L.card ≤ 4*A.card*m^2 + 2*A.card*k := by
    refine shallow_ends e strict ?_ m
    intro p a
    obtain ⟨b,c⟩ := mem_sdiff.mp a
    refine (card_le_card ?_).trans (few p b)
    intro i ei
    obtain ⟨t,w⟩ := mem_filter.mp ei
    exact mem_filter.mpr ⟨t,mem_symmDiff.mpr (Or.inl ⟨mem_filter.mpr ⟨ys b,w⟩,c⟩)⟩
  have r : m*H.card ≤ 4*A.card*m^2 + 2*A.card*k := by
    refine shallow_ends e.neg weak ?_ m
    intro p a
    obtain ⟨b,c⟩ := mem_inter.mp a
    refine (card_le_card ?_).trans (few p b)
    intro i ei
    obtain ⟨t,w⟩ := mem_filter.mp ei
    rw [invert_value,neg_le_neg_iff] at w
    exact mem_filter.mpr ⟨t,mem_symmDiff.mpr (Or.inr ⟨c,fun i => w.not_gt (mem_filter.mp i).2⟩)⟩
  have sub : (T.filter fun i => ∃ p ∈ Y, p ∈ dev f S X v h i) ⊆ L ∪ H := by
    intro i a
    obtain ⟨j,p,b,t⟩ := mem_filter.mp a
    rcases mem_symmDiff.mp t with ⟨u,w⟩|⟨u,w⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨j,p,mem_sdiff.mpr ⟨b,w⟩,(mem_filter.mp u).2⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨j,p,mem_inter.mpr ⟨b,u⟩,?_⟩)
    simp only [invert_value,neg_le_neg_iff]
    exact le_of_not_gt fun h' => w (mem_filter.mpr ⟨xs u,h'⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card sub).trans (card_union_le ..))).trans ?_
  rw [mul_add]
  exact (Nat.add_le_add l r).trans_eq (by ring)

end
end OrchardRoots.Depth

#print axioms OrchardRoots.Depth.few_deviations
