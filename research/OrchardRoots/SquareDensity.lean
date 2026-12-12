import ReadFrame

/-!
# Many pairs whose four cross pairs occur in prescribed roles
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}

def squares (T : Finset ι) (f : ι → Fin 4 → α) := (T ×ˢ T).filter fun e => Link T f e.1 e.2

lemma few_orders [Fintype α] (T : Finset ι) (f : ι → Fin 4 → α) :
    (full (graph T f)).card ≤ (squares T f).card*256 := by
  let Z := fun e : ι × ι => labels f e.1 e.2
  let B := fun e => Z e ×ˢ Z e ×ˢ Z e ×ˢ Z e
  have c : full (graph T f) ⊆ (squares T f).biUnion B := by
    rintro ⟨a,b,c,d⟩ i
    obtain ⟨r,k,s,l,u,v,w,x,y⟩ := unshuffle (mem_filter.mp i).2
    exact mem_biUnion.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨k,l⟩,u⟩,
      mem_product.mpr ⟨v,mem_product.mpr ⟨w,mem_product.mpr ⟨x,y⟩⟩⟩⟩
  refine (card_le_card c).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro e _
  have small : (Z e).card ≤ 4 := card_image_le.trans (by simp)
  simp only [B,card_product]
  exact Nat.mul_le_mul small (Nat.mul_le_mul small (Nat.mul_le_mul small small))

theorem square_density (C : ℕ) (cp : 0 < C) :
    ∃ K : ℕ, 0 < K ∧ ∀ {α ι : Type} [Fintype α] {T : Finset ι}
        {f : ι → Fin 4 → α}, Unique T f → (Fintype.card α)^2 ≤ C*T.card →
        (Fintype.card α)^4 ≤ K*(squares T f).card := by
  obtain ⟨K,kp,w⟩ := four_removal (16*C) (by positivity)
  refine ⟨K,kp,?_⟩
  intro α ι _ T f u m
  have s := (w _ (packed u m)).trans (Nat.mul_le_mul_left K (few_orders T f))
  rw [Fintype.card_prod,Fintype.card_fin,mul_pow,show 4^4 = (256:ℕ) by decide,
    ← mul_assoc K,mul_comm _ 256] at s
  exact Nat.le_of_mul_le_mul_left s (by decide)

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.few_orders
#print axioms OrchardRoots.Frame.square_density
