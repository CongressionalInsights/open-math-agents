import MirrorJoins
import ColorRoles

/-!
# A disjoint partial Latin table with the actual marks from one slot
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


variable {ι I : Type} {S : Finset I} {A : Finset P} {k : ℕ}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j : ι}

def shade {A : Finset P} (c : Paint A) (l : Fin 3) := A.filter fun p => color c p = l

lemma disjoint_colors (c : Paint A) {a b : Fin 3} (ne : a ≠ b) :
    Disjoint (shade c a) (shade c b) :=
  disjoint_left.mpr fun _ h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)

lemma slot_line (o : Table A S x z y s) (diff : i ≠ j) {a : I} (h : a ∈ S) :
    z a i ∈ line[ℝ,x a i,y a] := by
  have e := (o.cell a h).on.col i
  have det : wedge (x a i-z a i) (y a-z a i) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at e ⊢
    linear_combination -e
  obtain ⟨t,ht⟩ := det_line ((o.cell _ h).apart diff) det
  exact ht.symm ▸ affine_mem _ _ t

def atSlot (x z : I → ι → P) (y : I → P) (i : ι) (a : I) : Triple := (x a i,y a,z a i)

lemma slot_table (cap : Green69.AtMostOnLine k A) (o : Table A S x z y s)
    (rev : ReverseUnique S z y) (diff : i ≠ j) :
    ∃ U ⊆ S, S.card ≤ 27*U.card ∧ ∃ L : Latin,
      Energy.Planar A k L ∧ L.T.card = U.card ∧ L.T = U.image (atSlot x z y i) := by
  obtain ⟨c,U,us,b,role⟩ := color_roles (S := S) (fun a => x a i) y (fun a => z a i)
    (fun a h => ⟨o.mx _ h i,o.my _ h,o.mz _ h i,(o.cell _ h).apart diff,
      (o.cell _ h).separated diff,Ne.symm ((mirror (o.cell _ h)).apart diff)⟩)
  let t := atSlot x z y i
  let T := U.image t
  have rep (p q r : P) (m : (p,q,r) ∈ T) :
      ∃ a ∈ U, x a i = p ∧ y a = q ∧ z a i = r := by
    simpa only [T,mem_image,t,atSlot,Prod.mk.injEq] using m
  have ub : T ⊆ shade c 0 ×ˢ (shade c 1 ×ˢ shade c 2) := by
    intro u hu
    obtain ⟨a,h,rfl⟩ := mem_image.mp hu
    obtain ⟨l,r,k⟩ := role _ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨o.mx a (us h) i,l⟩,mem_product.mpr
      ⟨mem_filter.mpr ⟨o.my a (us h),r⟩,mem_filter.mpr ⟨o.mz a (us h) i,k⟩⟩⟩
  have xy (p q r r' : P) (a : (p,q,r) ∈ T) (b : (p,q,r') ∈ T) : r = r' := by
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := rep _ _ _ a
    obtain ⟨v,hv,h,j,rfl⟩ := rep _ _ _ b
    rw [o.pivot _ (us hv) _ (us hu) (o.sameX _ (us hv) _ (us hu) i h) j]
  have xz (p q q' r : P) (a : (p,q,r) ∈ T) (b : (p,q',r) ∈ T) : q = q' := by
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := rep _ _ _ a
    obtain ⟨v,hv,h,rfl,j⟩ := rep _ _ _ b
    rw [o.pair _ (us hv) _ (us hu) (o.sameX _ (us hv) _ (us hu) i h)
      (o.sameZ _ (us hv) _ (us hu) i j)]
  have yz (p p' q r : P) (a : (p,q,r) ∈ T) (b : (p',q,r) ∈ T) : p = p' := by
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := rep _ _ _ a
    obtain ⟨v,hv,rfl,j,h⟩ := rep _ _ _ b
    rw [rev _ (us hv) _ (us hu) (o.sameZ _ (us hv) _ (us hu) i h) j]
  let L : Latin := ⟨_,_,_,T,ub,xy,xz,yz⟩
  refine ⟨U,us,b,L,⟨cap,filter_subset ..,filter_subset ..,filter_subset ..,
    disjoint_colors c (by decide : (0:Fin 3) ≠ 1),disjoint_colors c (by decide : (0:Fin 3) ≠ 2),
    disjoint_colors c (by decide : (1:Fin 3) ≠ 2),?_⟩,?_,rfl⟩
  · intro u hu
    obtain ⟨a,h,rfl⟩ := mem_image.mp hu
    exact slot_line o diff (us h)
  apply card_image_of_injOn
  intro u hu v hv e
  obtain ⟨g,h⟩ := Prod.mk.inj e
  exact o.pivot _ (us hu) _ (us hv) (o.sameX _ (us hu) _ (us hv) i g) (Prod.mk.inj h).1

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.slot_table
