import AtRest

/-!
# Combining individually available motions without losing any eligible endpoint
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I : Type} {T U : Finset I} {x y z : I → P} {A : Finset P}
  {u v g h : P → P} {k n C : ℕ}

def Stays (T : Finset I) (x y z : I → P) (u g : P → P) :=
  ∀ i ∈ T, wedge (u (x i)) (z i - y i) + wedge (x i - y i) (g (z i)) = 0

/-- Every prescribed first-order velocity is possible at this point, while
holding the middle marks fixed on the entire family. -/
def Mobile (T : Finset I) (x y z : I → P) (a : P) :=
  ∀ b : P, ∃ u g, Stays T x y z u g ∧ u a = b

lemma Stays.sub (d : Stays T x y z u g) (s : U ⊆ T) : Stays U x y z u g :=
  fun _ e => d _ (s e)

def mix (u v : P → P) (t : ℝ) (a : P) := u a + t • v a

lemma Stays.mix (d : Stays T x y z u g) (e : Stays T x y z v h) (t : ℝ) :
    Stays T x y z (Fixed.mix u v t) (Fixed.mix g h t) := by
  intro i hi
  have j := d i hi
  have l := e i hi
  simp only [Fixed.mix,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,wedge] at j l ⊢
  linear_combination j + t*l

lemma mix_test (u v b : P → P) (t : ℝ) (a : P) :
    wedge (b a) (mix u v t a) = wedge (b a) (u a) + t*wedge (b a) (v a) := by
  simp only [mix,wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma avoids_test (D : Finset P) (b : P → P)
    (p : ∀ a ∈ D, ∃ v h, Stays T x y z v h ∧ wedge (b a) (v a) ≠ 0) :
    ∃ u g, Stays T x y z u g ∧ ∀ a ∈ D, wedge (b a) (u a) ≠ 0 := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,fun _ => 0,by simp [Stays,wedge],by simp⟩
  | @insert a D _ ih =>
    obtain ⟨u,g,d,nd⟩ := ih (fun _ ha => p _ (mem_insert_of_mem ha))
    obtain ⟨v,h,e,ne⟩ := p a (mem_insert_self ..)
    let bad (c : P) := -wedge (b c) (u c) / wedge (b c) (v c)
    obtain ⟨t,nt⟩ := Infinite.exists_notMem_finset ((insert a D).image bad)
    refine ⟨_,_,d.mix e t,?_⟩
    intro c hc zero
    rw [mix_test] at zero
    have q : wedge (b c) (v c) ≠ 0 := by
      intro o
      rw [o,mul_zero,add_zero] at zero
      rcases mem_insert.mp hc with rfl|w
      · exact ne o
      exact nd c w zero
    exact nt (mem_image.mpr ⟨c,hc,(div_eq_iff q).mpr (by linarith)⟩)

/-- Individual surjectivity of evaluation suffices for a single pair of
motions to have rank two at every prescribed endpoint simultaneously. -/
theorem simultaneous_motion (D : Finset P) (p : ∀ a ∈ D, Mobile T x y z a) :
    ∃ u v g h, Stays T x y z u g ∧ Stays T x y z v h ∧
      ∀ a ∈ D, wedge (u a) (v a) ≠ 0 := by
  let b := fun _ : P => ((0,1) : P)
  have test (a) (ha : a ∈ D) : ∃ v h, Stays T x y z v h ∧ wedge (b a) (v a) ≠ 0 := by
    obtain ⟨v,h,d,e⟩ := p a ha (1,0)
    exact ⟨v,h,d,by simp [e,b,wedge]⟩
  obtain ⟨u,g,d,f⟩ := avoids_test D b test
  have next (a) (ha : a ∈ D) : ∃ v h, Stays T x y z v h ∧ wedge (u a) (v a) ≠ 0 := by
    obtain ⟨v,h,e,r⟩ := p a ha (b a)
    exact ⟨v,h,e,by rw [r,wedge_swap];exact neg_ne_zero.mpr (f a ha)⟩
  obtain ⟨v,h,e,j⟩ := avoids_test D u next
  exact ⟨u,v,g,h,d,e,j⟩

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.simultaneous_motion
