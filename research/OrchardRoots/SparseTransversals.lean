import MenelausTest

/-!
# Few triangles have a collinear transversal of three additional sample points
-/

namespace OrchardRoots.Menelaus
open Finset
open scoped Classical
noncomputable section

open Motion (wedge wedge_smul wedge_smul')
open Spatial (Plane)
variable {a b c p q z : Plane} {s t α β : ℝ}
variable {A B : Finset Plane} {k n C M K : ℕ}

lemma supply (cap : Capped A k) (a : Plane) :
    ∃ S : Fin k → Plane → ℝ, (∀ i b, S i b ≠ 0) ∧
      ∀ b p, p ∈ A → Side a b p → ∃ i, S i b = weight a b p := by
  have e (b : Plane) : ∃ f : Fin k → Plane, ∀ p ∈ choices A a b, ∃ i, f i = p := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(choices A a b) ≤ Fintype.card (Fin k) by
        simpa using choice_bound cap a b)
    refine ⟨Function.extend f Subtype.val 0,?_⟩
    intro p i
    exact ⟨f ⟨p,i⟩,f.injective.extend_apply Subtype.val 0 ⟨p,i⟩⟩
  choose f h using e
  refine ⟨fun i b => weight a b (f b i),fun _ _ => weight_ne _ _ _,?_⟩
  intro b p i j
  obtain ⟨u,r⟩ := h b p (mem_filter.mpr ⟨i,j⟩)
  exact ⟨u,congrArg (weight a b) r⟩

def badPairs (A : Finset Plane) (a : Plane) :=
  (A ×ˢ A).filter fun v => ∃ p ∈ A, ∃ q ∈ A, ∃ z ∈ A, Cut a v.1 v.2 p q z

/-- The apex is arbitrary. Each of the other five points belongs to the same sample.
All cuts of the three sides are allowed. -/
theorem transversal_sparse (k C : ℕ) (kp : 0 < k) (cp : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ A : Finset Plane, A.card ≤ n → Capped A k →
      ∀ a : Plane, C*(badPairs A a).card < n^2 := by
  obtain ⟨N,l⟩ := Spatial.agreement_sparse k (C*(k*k)) kp (by positivity)
  refine ⟨N,?_⟩
  intro n dn A an cap a
  obtain ⟨S,ne,m⟩ := supply cap a
  let J := (univ : Finset (Fin k × Fin k))
  let U := fun i : Fin k × Fin k => Spatial.agreements A (S i.1) (S i.2)
  have y : badPairs A a ⊆ J.biUnion U := by
    rintro ⟨b,c⟩ e
    obtain ⟨bc,p,ep,q,eq,z,ez,t⟩ := mem_filter.mp e
    obtain ⟨ib,ic⟩ := mem_product.mp bc
    obtain ⟨i,f⟩ := m b p ep t.2.2.1
    obtain ⟨j,g⟩ := m c q eq t.2.2.2.1
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,t.agrees f g ib ic ez⟩
  have non : J.Nonempty := ⟨(⟨0,kp⟩,⟨0,kp⟩),mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_max_image J (fun j => (U j).card) non
  have b := (card_le_card y).trans (card_biUnion_le_card_mul _ _ _ hi)
  rw [show J.card = k*k by simp [J]] at b
  refine lt_of_le_of_lt (Nat.mul_le_mul_left C b) ?_
  rw [←mul_assoc]
  exact l n dn A an cap _ _ (fun _ _ => ne _ _) (fun _ _ => ne _ _)

end
end OrchardRoots.Menelaus

#print axioms OrchardRoots.Menelaus.supply
#print axioms OrchardRoots.Menelaus.transversal_sparse
