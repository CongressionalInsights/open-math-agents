import ZoneChain

/-!
# A highest shallow crossing between the two speed classes
-/

namespace OrchardRoots.Zone
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {A B H L R U V : Finset α} {𝓑 : Finset (Finset α)}
  {p q a b : α} {s t r w : ℝ} {m k d : ℕ}
variable {f : Wires α}
open Wires


lemma cross_vertex_cover (u : Set.InjOn f.speed ↑B) (k : ℕ) :
    ∃ A : Finset α, A.card ≤ k ∧
      ∀ p q, 0 < f.speed p → f.speed q ≤ 0 → f.Hit B k p q → p ∈ A ∨ q ∈ A := by
  let M := (B ×ˢ B).filter fun a =>
    0 < f.speed a.1 ∧ f.speed a.2 ≤ 0 ∧ f.Hit B k a.1 a.2
  have entry (p q) (h : 0 < f.speed p) (j : f.speed q ≤ 0) (a : f.Hit B k p q) :
      (p,q) ∈ M := by
    have s := a.here u
    exact mem_filter.mpr ⟨mem_product.mpr ⟨s.1,s.2.1⟩,h,j,a⟩
  rcases M.eq_empty_or_nonempty with t|t
  · refine ⟨∅,by simp,fun p q h j a => ?_⟩
    have e := entry _ _ h j a
    rw [t] at e
    exact (notMem_empty _ e).elim
  obtain ⟨⟨x,y⟩,e,top⟩ := exists_max_image M (fun a => f.value a.1 (f.meet a.1 a.2)) t
  have l := (mem_filter.mp e).2.2.2.here u
  refine ⟨_,l.2.2.2.2,?_⟩
  intro p q h j a
  have le : f.value p (f.meet p q) ≤ f.value x (f.meet x y) := top _ (entry p q h j a)
  have g := a.here u
  rcases le_total (f.meet x y) (f.meet p q) with b|b
  · exact Or.inl (mem_filter.mpr ⟨g.1,le_trans
      (show f.value p (f.meet x y) ≤ f.value p (f.meet p q) from
        add_le_add_right (mul_le_mul_of_nonneg_right b h.le) _) le⟩)
  rw [g.2.2.2.1] at le
  exact Or.inr (mem_filter.mpr ⟨g.2.1,le_trans
    (show f.value q (f.meet x y) ≤ f.value q (f.meet p q) from
      add_le_add_right (mul_le_mul_of_nonpos_right b j) _) le⟩)

theorem cross_cover (u : Set.InjOn f.speed ↑B) (k : ℕ) :
    ∃ P : Finset (α × α), P.card ≤ k*(2*k) ∧
      ∀ p q, 0 < f.speed p → f.speed q ≤ 0 → f.Hit B k p q → Covers P p q := by
  obtain ⟨A,a,c⟩ := cross_vertex_cover u k
  refine ⟨stars f k A (fun _ => B),
    (stars_bound (fun _ _ => u)).trans (Nat.mul_le_mul_right _ a),?_⟩
  intro p q hp hq h
  have e := h.here u
  rcases c p q hp hq h with g|g
  · exact Or.inl (in_stars (L := fun _ => B) h g Subset.rfl e.1 e.2.1)
  exact Or.inr (in_stars (L := fun _ => B) h.flip g Subset.rfl e.2.1 e.1)

end
end OrchardRoots.Zone

#print axioms OrchardRoots.Zone.cross_vertex_cover
#print axioms OrchardRoots.Zone.cross_cover
