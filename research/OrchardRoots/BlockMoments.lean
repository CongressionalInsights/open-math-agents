import EventBlocks

/-!
# A lower bound on close ordered pairs in every dense zone
-/

namespace OrchardRoots.Band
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

open Belt (region dist triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}
variable {B₀ H : Finset ℕ}

variable {β : Type} {T₀ : Finset β} {x₀ : β → α} {v₀ : β → ℝ}


lemma block_moment {γ : Type} (G : Finset γ) (F : γ → Finset β) (P : Finset (β × β))
    (sub : ∀ i ∈ G, F i ×ˢ F i ⊆ P)
    (few : ∀ b : β, ∀ W ⊆ G, (∀ i ∈ W, b ∈ F i) → W.card ≤ m) :
    (∑ i ∈ G, (F i).card)^2 ≤ G.card * (P.card*m) := by
  have cs : (∑ i ∈ G, (F i).card)^2 ≤ G.card * ∑ i ∈ G, (F i).card^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) G 1 (fun i => (F i).card)
  let R := fun i (p : β × β) => p ∈ F i ×ˢ F i
  have rev : ∑ i ∈ G, (P.filter (R i)).card =
      ∑ p ∈ P, (G.filter fun i => R i p).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have one (p) (_ : p ∈ P) : (G.filter fun i => R i p).card ≤ m :=
    few p.1 _ (filter_subset ..) (fun _ e => (mem_product.mp (mem_filter.mp e).2).1)
  have h := sum_le_sum one
  rw [sum_const,smul_eq_mul] at h
  refine cs.trans (Nat.mul_le_mul_left _ (le_trans ?_ (rev.le.trans h)))
  refine sum_le_sum fun i e => ?_
  rw [sq,←card_product]
  exact card_le_card fun _ j => mem_filter.mpr ⟨sub i e j,j⟩

theorem zone_moment (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (mp : 0 < m) (ma : m ≤ A.card) (md : m ≤ d)
    (e : ∀ b ∈ T₀, x₀ b ∈ A) (a : ∀ b ∈ T₀, Near f A d (v₀ b) (x₀ b))
    (P : Finset (β × β))
    (all : ∀ i ∈ T₀, ∀ j ∈ T₀, dist (above f A (v₀ i) (x₀ i))
      (above f A (v₀ j) (x₀ j)) ≤ 26*m → (i,j) ∈ P) :
    (T₀.card*m)^2 ≤ 4100000*A.card*d*P.card := by
  let G := labels f A d m
  let F := member f A T₀ x₀ v₀ m
  have sup (i) (_ : i ∈ G) : F i ×ˢ F i ⊆ P := by
    rintro ⟨l,k⟩ h
    obtain ⟨b,v⟩ := mem_product.mp h
    obtain ⟨b₁,b₂,b₃⟩ := mem_filter.mp b
    obtain ⟨a₁,a₂,a₃⟩ := mem_filter.mp v
    exact all _ b₁ _ a₁ (diameter u c mp b₂ a₂ b₃ a₃)
  have reuse (b) (W : Finset Label) (_ : W ⊆ G) := few_uses f A T₀ x₀ v₀ m W b
  have h := block_moment G F P sup reuse
  refine ((Nat.pow_le_pow_left (many_uses e a m) 2).trans h).trans ?_
  rw [mul_comm P.card,←mul_assoc]
  exact Nat.mul_le_mul_right _ (total_blocks u c mp ma md)

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.block_moment
#print axioms OrchardRoots.Band.zone_moment
