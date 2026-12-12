import Diagrams

/-!
# Disjoint role sets in a dense family of original triples
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


abbrev Paint (A : Finset P) := ↥A → Fin 3

def color {A : Finset P} (c : Paint A) (p : P) : Fin 3 :=
  if h : p ∈ A then c ⟨p,h⟩ else 0

def rainbow {A : Finset P} (x y z : P) (c : Paint A) : Prop :=
  color c x = 0 ∧ color c y = 1 ∧ color c z = 2

lemma single_paint {A : Finset P} {x y z : P} (mx : x ∈ A) (my : y ∈ A) (mz : z ∈ A)
    (a : x ≠ y) (b : x ≠ z) (g : y ≠ z) :
    (univ : Finset (Paint A)).card ≤ 27 * (univ.filter (rainbow (A := A) x y z)).card := by
  let redo (c : Paint A) : Paint A := fun p =>
    if p.val = x then 0 else if p.val = y then 1 else if p.val = z then 2 else c p
  let recover (c : Paint A) := ((color c x,color c y,color c z),redo c)
  let F := univ.filter (rainbow (A := A) x y z)
  have sub : Set.MapsTo recover (↑(univ : Finset (Paint A)) : Set (Paint A))
      (↑((univ : Finset (Fin 3 × Fin 3 × Fin 3)) ×ˢ F)) := by
    intro c _
    refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    show rainbow x y z (redo c)
    simp [rainbow,color,redo,mx,my,mz,a.symm,b.symm,g.symm]
  have inj : Function.Injective recover := by
    intro c d e
    obtain ⟨l,h⟩ := Prod.mk.inj e
    obtain ⟨l,r,s⟩ : c ⟨x,mx⟩ = d ⟨x,mx⟩ ∧ c ⟨y,my⟩ = d ⟨y,my⟩ ∧ c ⟨z,mz⟩ = d ⟨z,mz⟩ := by
      simpa [color,mx,my,mz] using l
    funext p
    by_cases u : p.val = x
    · rw [show p = ⟨x,mx⟩ from Subtype.ext u,l]
    by_cases v : p.val = y
    · rw [show p = ⟨y,my⟩ from Subtype.ext v,r]
    by_cases w : p.val = z
    · rw [show p = ⟨z,mz⟩ from Subtype.ext w,s]
    simpa [redo,u,v,w] using congrFun h p
  exact (card_le_card_of_injOn recover sub inj.injOn).trans_eq (by
    rw [card_product,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin])

theorem color_roles {I : Type} {A : Finset P} {S : Finset I} (x y z : I → P)
    (ok : ∀ i ∈ S, x i ∈ A ∧ y i ∈ A ∧ z i ∈ A ∧ x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    ∃ (c : Paint A) (U : Finset I), U ⊆ S ∧ S.card ≤ 27*U.card ∧
      ∀ i ∈ U, rainbow (x i) (y i) (z i) c := by
  let T := (univ : Finset (Paint A))
  let F := fun c : Paint A => S.filter fun i => rainbow (x i) (y i) (z i) c
  obtain ⟨c,_,top⟩ := T.exists_max_image (fun c => (F c).card) univ_nonempty
  refine ⟨c,F c,filter_subset ..,?_,fun _ e => (mem_filter.mp e).2⟩
  apply le_of_mul_le_mul_right _ (card_pos.mpr (show T.Nonempty from univ_nonempty))
  calc
    _ = ∑ _ ∈ S, T.card := by simp
    _ ≤ ∑ i ∈ S, 27*(T.filter (rainbow (x i) (y i) (z i))).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h,j,k,a,b,d⟩ := ok i hi
      exact single_paint h j k a b d
    _ = 27 * ∑ c ∈ T, (F c).card := by
      rw [← mul_sum]
      exact congrArg (27*·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        fun i c => rainbow (x i) (y i) (z i) c)
    _ ≤ 27 * ∑ _ ∈ T, (F c).card := Nat.mul_le_mul_left _ (sum_le_sum top)
    _ = _ := by rw [sum_const,smul_eq_mul];ring

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.color_roles
