import StraddleCharge

/-!
# Covering the crossings between signs or involving reference ties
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

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}


def opposites (f : Wires α) (A B : Finset α) (k : ℕ) :=
  (A ×ˢ A).filter fun b => across f A B k b.1 b.2

theorem opposites_bound (f : Wires α) (A B : Finset α) (k : ℕ) :
    (opposites f A B k).card ≤ 4*k^2 := by
  let V := opposites f A B k
  let F := fun b : α × α => f.speed b.1 ≤ f.speed b.2
  let g := fun i : α × α => f.meet i.1 i.2
  have cost (J : Finset (α × α)) (l : J ⊆ V) :=
    ordered_cost (J := J) (A := A) (B := B) (k := k) (f := f)
      (fun _ e => (mem_filter.mp (l e)).2)
  have left : (V.filter F).card ≤ 2*k^2 := by
    apply cost _ (filter_subset ..)
    intro U sub e
    obtain ⟨a,j,best⟩ := exists_max_image U g e
    refine ⟨a,j,?_⟩
    intro b i
    obtain ⟨l,h⟩ := mem_filter.mp (sub i)
    have q : across f A B k b.1 b.2 := (mem_filter.mp l).2
    exact Wires.after h q.2.2.equal.symm (best b i)
  have right : (V.filter fun b => ¬F b).card ≤ 2*k^2 := by
    apply cost _ (filter_subset ..)
    intro U sub e
    obtain ⟨a,j,best⟩ := exists_min_image U g e
    refine ⟨a,j,?_⟩
    intro b i
    obtain ⟨l,h⟩ := mem_filter.mp (sub i)
    have q : across f A B k b.1 b.2 := (mem_filter.mp l).2
    exact Wires.before (le_of_not_ge h) q.2.2.equal.symm (best b i)
  have q : (V.filter F).card + (V.filter fun b => ¬F b).card = V.card :=
    card_filter_add_card_filter_not _
  change V.card ≤ _
  omega

lemma Corner.straddles (e : Corner f A B k p q s)
    (u : Set.InjOn f.speed ↑A) (a : p ∈ B) (b : q ∉ B) :
    (p,q) ∈ opposites f A B k := by
  have eq := meet_unique (show f.speed p ≠ f.speed q from
    fun w => e.diff (u e.left e.right w)) e.equal
  exact mem_filter.mpr ⟨mem_product.mpr ⟨e.left,e.right⟩,a,b,eq.symm ▸ e⟩

def equal_pairs (f : Wires α) (A : Finset α) (t : ℝ) (k : ℕ) :=
  Zone.stars (inversion f) k (A.filter fun p => f.value p t = 0) (fun _ => A \ f.act A t)

lemma equal_pairs_bound (u : Set.InjOn f.speed ↑A) (c : Cap f A 4) (t : ℝ) (k : ℕ) :
    (equal_pairs f A t k).card ≤ 4*(2*k) := by
  have i := (inversion_inj u).mono (coe_subset.mpr
    (show A \ f.act A t ⊆ A from sdiff_subset))
  exact (Zone.stars_bound (fun _ _ => i)).trans (Nat.mul_le_mul_right _ (c _ _))

lemma Corner.bottom (e : Corner f A (f.act A t) k p q s)
    (a : p ∉ f.act A t) (b : q ∉ f.act A t) :
    Covers (equal_pairs f A t k) p q ∨
      (inversion f).Hit ((inversion f).act A t) k p q := by
  have d := e.nonpos a b
  have m : p ∈ A \ f.act A t := mem_sdiff.mpr ⟨e.left,a⟩
  have n : q ∈ A \ f.act A t := mem_sdiff.mpr ⟨e.right,b⟩
  have lp : f.value p t ≤ 0 := le_of_not_gt fun l => a (mem_filter.mpr ⟨e.left,l⟩)
  have lq : f.value q t ≤ 0 := le_of_not_gt fun l => b (mem_filter.mpr ⟨e.right,l⟩)
  rcases lp.eq_or_lt with v|v
  · exact Or.inl (Or.inl (Zone.in_stars (L := fun _ => A \ f.act A t) d
      (mem_filter.mpr ⟨e.left,v⟩) Subset.rfl m n))
  rcases lq.eq_or_lt with w|w
  · exact Or.inl (Or.inr (Zone.in_stars (L := fun _ => A \ f.act A t) d.flip
      (mem_filter.mpr ⟨e.right,w⟩) Subset.rfl n m))
  right
  apply d.restrict
  · intro r i
    obtain ⟨er,g⟩ := mem_filter.mp i
    rw [opposite] at g
    exact mem_sdiff.mpr ⟨er,fun j => (neg_pos.mp g).not_ge (mem_filter.mp j).2.le⟩
  · exact mem_filter.mpr ⟨e.left,by rw [opposite]; exact neg_pos.mpr v⟩
  exact mem_filter.mpr ⟨e.right,by rw [opposite]; exact neg_pos.mpr w⟩

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.opposites_bound
#print axioms OrchardRoots.Belt.equal_pairs_bound
#print axioms OrchardRoots.Belt.Corner.bottom
