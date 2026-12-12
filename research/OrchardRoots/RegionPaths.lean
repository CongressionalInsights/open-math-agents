import WireSigns

/-!
# Every short segment stays inside a slightly wider zone
-/

namespace OrchardRoots.Belt
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}


def dist (X Y : Finset α) := (X ∆ Y).card

lemma flip (X Y : Finset α) : dist X Y = dist Y X := by
  rw [dist,dist,symmDiff_comm]

lemma triangle (X Y Z : Finset α) : dist X Z ≤ dist X Y + dist Y Z :=
  (card_le_card (show X ∆ Z ⊆ X ∆ Y ∪ Y ∆ Z from symmDiff_triangle ..)).trans
    (card_union_le ..)

lemma between (l : u ∈ segment ℝ x y) :
    paint f A u ∆ paint f A x ⊆ paint f A x ∆ paint f A y := by
  intro p e
  rcases mem_symmDiff.mp e with ⟨v,i⟩|⟨v,i⟩
  · exact mem_symmDiff.mpr (Or.inr ⟨(mem_union.mp (union l v)).resolve_left i,i⟩)
  exact mem_symmDiff.mpr (Or.inl ⟨v,fun j => i (inter l (mem_inter.mpr ⟨v,j⟩))⟩)

def zone (f : Wires α) (A : Finset α) (D : ℕ) :=
  A.powerset.filter fun X => (∃ x : ℝ², paint f A x = X) ∧
    ∃ s, dist X (f.act A s) ≤ D

lemma region_ok (i : dist (paint f A x) (f.act A s) ≤ D) : paint f A x ∈ zone f A D :=
  mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),⟨x,rfl⟩,s,i⟩

lemma trace_set (b : dist (paint f A x) (paint f A y) ≤ k)
    (e : dist (paint f A x) (f.act A s) ≤ D) :
    ∃ H ⊆ zone f A (k+D), H.card ≤ 2^k ∧
      (∀ z, z ∈ H ↔ ∃ w ∈ segment ℝ x y, paint f A w = z) := by
  let V := (paint f A x ∆ paint f A y).powerset
  let H := V.filter fun L => ∃ w ∈ segment ℝ x y, paint f A w ∆ paint f A x = L
  let ψ := fun L => L ∆ paint f A x
  have eq (X) : ψ (X ∆ paint f A x) = X := symmDiff_left_involutive _ _
  have sz : V.card ≤ 2^k := by
    unfold V
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) b
  refine ⟨H.image ψ,?_,card_image_le.trans ((card_filter_le ..).trans sz),?_⟩
  · intro Z ez
    obtain ⟨L,j,rfl⟩ := mem_image.mp ez
    obtain ⟨_,w,l,rfl⟩ := mem_filter.mp j
    rw [eq]
    exact region_ok ((triangle _ (paint f A x) _).trans (Nat.add_le_add
      ((card_le_card (between l)).trans b) e))
  intro Z
  constructor
  · intro z
    obtain ⟨L,j,rfl⟩ := mem_image.mp z
    obtain ⟨_,w,l,rfl⟩ := mem_filter.mp j
    exact ⟨w,l,(eq _).symm⟩
  rintro ⟨w,l,rfl⟩
  exact mem_image.mpr ⟨_,mem_filter.mpr
    ⟨mem_powerset.mpr (between l),w,l,rfl⟩,eq _⟩

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.trace_set
