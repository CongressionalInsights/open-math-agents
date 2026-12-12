import ZoneSupport

/-!
# One shallow level over every active set costs at most twice its capacity
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


def shallow_sets (f : Wires α) (A : Finset α) (k : ℕ) (s w : ℝ) :=
  (f.sets A).filter fun B => (f.below B s w).card ≤ k

def pool (f : Wires α) (A : Finset α) (k : ℕ) (s w : ℝ) :=
  (shallow_sets f A k s w).biUnion fun B => f.below B s w

lemma pool_sub (h : B ∈ f.sets A) (sh : (f.below B s w).card ≤ k) :
    f.below B s w ⊆ pool f A k s w :=
  fun _ e => mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨h,sh⟩,e⟩

lemma cost_part {g : Finset α → Finset α} (nest : Nested ((f.sets A).image g))
    (sub : ∀ B, g B ⊆ B) :
    ((shallow_sets f A k s w).biUnion fun B => f.below (g B) s w).card ≤ k := by
  let R := shallow_sets f A k s w
  let I := R.image fun B => f.below (g B) s w
  have eq : (R.biUnion fun B => f.below (g B) s w) = I.biUnion id := by
    ext p
    simp [I]
  rw [eq]
  apply union_small
  · intro B b H h
    obtain ⟨X,j,rfl⟩ := mem_image.mp b
    obtain ⟨Y,l,rfl⟩ := mem_image.mp h
    exact (nest _ (mem_image_of_mem g (mem_filter.mp j).1)
      _ (mem_image_of_mem g (mem_filter.mp l).1)).imp
        (fun a => f.below_mono a _ _) (fun a => f.below_mono a _ _)
  intro B hb
  obtain ⟨X,j,rfl⟩ := mem_image.mp hb
  exact (card_le_card (f.below_mono (sub X) _ _)).trans (mem_filter.mp j).2

theorem pool_size (f : Wires α) (A : Finset α) (k : ℕ) (s w : ℝ) :
    (pool f A k s w).card ≤ 2*k := by
  have p := cost_part (k := k) (s := s) (w := w) (f.nested A).1 (fun _ => filter_subset ..)
  have q := cost_part (k := k) (s := s) (w := w) (f.nested A).2 (fun _ => filter_subset ..)
  rw [two_mul]
  refine le_trans (card_le_card ?_) ((card_union_le ..).trans (Nat.add_le_add p q))
  intro a e
  obtain ⟨B,b,l⟩ := mem_biUnion.mp e
  obtain ⟨j,h⟩ := mem_filter.mp l
  rw [← f.parts B,mem_union] at j
  exact mem_union.mpr (j.imp
    (fun t => mem_biUnion.mpr ⟨B,b,mem_filter.mpr ⟨t,h⟩⟩)
    (fun t => mem_biUnion.mpr ⟨B,b,mem_filter.mpr ⟨t,h⟩⟩))

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.pool_size
