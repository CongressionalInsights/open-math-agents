import Mathlib

/-!
# Exact counting of prescribed colors on the labels of a record
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {V U : Finset α} {P : Finset β} {E F : Finset ι}
    {A D : Finset (ι × ι)} {b r k m d n : ℕ} {e j : ι}

def extend (V : Finset α) {γ : Type} (z : γ) (f : V → γ) (x : α) :=
  if h : x ∈ V then f ⟨x,h⟩ else z

def prescribed (U : Finset α) {γ : Type} (f a : α → γ) :=
  ∀ x ∈ U, f x = a x

lemma tickets (z : Fin b) (a : α → Fin b) (sub : U ⊆ V) :
    b^U.card * (univ.filter fun f : V → Fin b => prescribed U (extend V z f) a).card =
      b^V.card := by
  let t (x : V) := if x.val ∈ U then ({a x.val} : Finset (Fin b)) else univ
  have eq : (univ.filter fun f : V → Fin b => prescribed U (extend V z f) a) =
      Fintype.piFinset t := by
    ext f
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro q x
      by_cases h : x.val ∈ U
      · simpa [t,h,extend,x.property] using q x.val h
      simp [t,h]
    intro q x i
    simpa [t,i,extend,sub i] using q ⟨x,sub i⟩
  have tc (x : V) : (t x).card = if x.val ∈ U then 1 else b := by
    by_cases h : x.val ∈ U <;> simp [t,h]
  rw [eq,Fintype.card_piFinset]
  simp_rw [tc]
  have inner : (univ.filter fun x : V => x.val ∈ U).card = U.card := by
    rw [←card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext a
    constructor
    · rintro i
      obtain ⟨x,j,rfl⟩ := mem_image.mp i
      exact (mem_filter.mp j).2
    intro h
    exact mem_image.mpr ⟨⟨a,sub h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have cut := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => x.val ∈ U)
  rw [inner,card_univ,Fintype.card_coe] at cut
  rw [prod_ite,prod_const_one,one_mul,prod_const,←pow_add,cut]

theorem pay_colors (V : Finset α) (z : Fin b) (E : Finset ι) (keys : ι → Finset α)
    (a : ι → α → Fin b) (size : ∀ e ∈ E, (keys e).card = k)
    (sub : ∀ e ∈ E, keys e ⊆ V) :
    b^k * (∑ f : V → Fin b, (E.filter fun e => prescribed (keys e) (extend V z f) (a e)).card)
      = b^V.card*E.card := by
  have eq : (∑ f : V → Fin b, (E.filter fun e => prescribed (keys e) (extend V z f) (a e)).card) =
      ∑ e ∈ E, (univ.filter fun f : V → Fin b => prescribed (keys e) (extend V z f) (a e)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (f : V → Fin b) (e : ι) => prescribed (keys e) (extend V z f) (a e))
  rw [eq,mul_sum,mul_comm (b^V.card),←smul_eq_mul,←sum_const]
  exact sum_congr rfl fun e i => by rw [← size e i]; exact tickets z (a e) (sub e i)

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.tickets
#print axioms OrchardRoots.Shore.pay_colors
