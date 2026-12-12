import TwoCurves

/-!
# Turning a dense table around while retaining the same records
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


variable {ι I : Type} {S : Finset I} {A : Finset P} {k : ℕ}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j : ι}

lemma representatives {J : Type} [DecidableEq J] (S : Finset I) (f : I → J) :
    ∃ T ⊆ S, T.card = (S.image f).card ∧ Set.InjOn f (↑T) := by
  rcases S.eq_empty_or_nonempty with rfl|h
  · exact ⟨∅,Subset.rfl,by simp,by simp⟩
  let _ : Nonempty I := ⟨h.choose⟩
  have pre (b) (m : b ∈ S.image f) : ∃ a ∈ S, f a = b := mem_image.mp m
  choose! g inside r using pre
  refine ⟨(S.image f).image g,image_subset_iff.mpr (fun _ m => inside _ m),
    card_image_of_injOn ?_,?_⟩
  · intro a ha b hb e
    exact (r a ha).symm.trans ((congrArg f e).trans (r b hb))
  intro a ha b hb e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rw [r u hu,r v hv] at e
  rw [e]

lemma mirror {X Z : ι → P} {Y : P} {s : ι → ℝ} (h : Cell X Z Y s) :
    Cell Z X Y (fun i => 1-s i) := by
  refine ⟨?_,h.nt,fun i => by simpa using h.nz i,?_⟩
  · intro i
    constructor
    · linear_combination (norm := module) (h.on i).2
    linear_combination (norm := module) (h.on i).1
  intro i j ne
  have u := h.sep i j ne
  rw [(h.on i).1,(h.on j).1,wedge_smul,wedge_smul'] at u
  rw [(h.on i).2,(h.on j).2,wedge_smul,wedge_smul']
  exact mul_ne_zero (neg_ne_zero.mpr (h.nz _)) (mul_ne_zero (neg_ne_zero.mpr (h.nz _))
    (right_ne_zero_of_mul (right_ne_zero_of_mul u)))

def ReverseUnique (S : Finset I) (z : I → ι → P) (y : I → P) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, z a = z b → y a = y b → a = b

lemma reverse_table (o : Table A S x z y s) (g : ReverseUnique S z y) :
    Table A S z x y (fun a i => 1 - s a i) :=
  ⟨o.mz,o.mx,o.my,fun a ha => mirror (o.cell a ha),o.sameZ,o.sameX,
    fun a ha b hb e f => o.pair a ha b hb f e,g⟩

lemma thin_reverse (cap : Capped A k) (o : Table A S x z y s) (ne : i ≠ j) :
    ∃ U ⊆ S, S.card ≤ k*U.card ∧ ReverseUnique U z y := by
  let f (a : I) := (z a i,y a)
  obtain ⟨U,hg,c,r⟩ := representatives S f
  refine ⟨U,hg,?_,fun a ma b mb ez ey => r ma mb (Prod.ext (congrFun ez i) ey)⟩
  rw [c,mul_comm]
  apply count_groups f _ _ le_rfl
  intro a ma T ts eq
  have inj : Set.InjOn (fun u => x u i) (↑T) := by
    intro u hu v hv h
    exact o.pivot u (ts hu) v (ts hv) (o.sameX _ (ts hu) _ (ts hv) i h)
      (congrArg Prod.snd ((eq u hu).trans (eq v hv).symm))
  rw [← card_image_of_injOn inj]
  have n : z a i ≠ y a := (mirror (o.cell _ ma)).apart ne
  refine cap _ (image_subset_iff.mpr fun u hu => o.mx u (ts hu) i) (z a i) (y a-z a i) ?_
  intro p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  apply det_line n
  have e := (o.cell _ (ts hu)).on.col i
  have u₁ : z u i = z a i := congrArg Prod.fst (eq _ hu)
  have u₂ : y u = y a := congrArg Prod.snd (eq _ hu)
  rw [u₁,u₂] at e
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at *
  linear_combination e

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.thin_reverse
