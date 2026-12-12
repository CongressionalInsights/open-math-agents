import ScalarLock

/-!
# One list of bounded size for every locked coordinate in any bounded sample
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

variable {I J A : Type} {w : Ultrafilter A}

def ScalarList (D : Finset (Rule J)) (M : ℕ) :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ M →
    ∀ (x : I → P) (y : J → ℝ) (i : I) (b : Fin 2), Locked x y i b →
      listed D y (atPt (x i) b)

theorem scalar_list (J : Type) [Finite J] (M : ℕ) :
    ∃ D : Finset (Rule J), ScalarList D M := by
  choose B h using fun t : Fin M × Fin 2 => lock_rules (Fin M) J t.1 t.2
  let D := univ.biUnion B
  refine ⟨D,?_⟩
  intro I _ n x y i b k s
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin M) by simpa)
  let z : Fin M → P := Function.extend f x 0
  have eq : z ∘ f = x := funext (fun a => f.injective.extend_apply x 0 a)
  have l : Locked z y (f i) b := by
    intro u p t
    rw [←eq] at k
    exact k (u ∘ f) (fun a c d => p (f a) (f c) (f d)) (fun a => t (f a))
  obtain ⟨F,m,nz,v⟩ := h (f i,b) z y s l
  have fd : F ∈ D := mem_biUnion.mpr ⟨(f i,b),mem_univ _,m⟩
  rw [←eq]
  unfold value curve
  rw [map_prod]
  exact prod_eq_zero (mem_filter.mpr ⟨fd,nz⟩) v

def contains (D : Finset (Rule J)) (y : J → ℝ) (p : P) :=
  ∀ b, listed D y (atPt p b)

lemma few_points (D : Finset (Rule J)) (y : J → ℝ) (A : Finset P)
    (h : ∀ p ∈ A, contains D y p) : A.card ≤ (degree D)^2 := by
  have low (f : P → ℝ) (b : Fin 2) (e : ∀ p, atPt p b = f p) :
      (A.image f).card ≤ degree D := by
    refine few_listed D y _ ?_
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    rw [←e]
    exact h _ hp b
  have sub : A ⊆ (A.image Prod.fst) ×ˢ (A.image Prod.snd) :=
    fun _ hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,sq]
  exact Nat.mul_le_mul (low _ 0 (fun _ => rfl)) (low _ 1 (fun _ => rfl))

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.scalar_list
#print axioms OrchardRoots.Freeze.few_points
