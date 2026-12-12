import BothSextics
import MobilePoints

/-!
# Pulling the two curves back to a subfamily of original records
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I : Type} {T U : Finset I} {x y z : I → P} {A : Finset P}
  {u v g h : P → P} {k n C : ℕ}

def pair (x z : I → P) (i : I) := (x i,z i)

/-- Only the two endpoints together need to identify the record. -/
structure Records (A : Finset P) (T : Finset I) (x y z : I → P) : Prop where
  left : ∀ i ∈ T, x i ∈ A
  middle : ∀ i ∈ T, y i ∈ A
  right : ∀ i ∈ T, z i ∈ A
  apart : ∀ i ∈ T, x i ≠ z i
  last : ∀ i ∈ T, z i ≠ y i
  line : ∀ i ∈ T, z i ∈ line[ℝ,y i,x i]
  inj : Set.InjOn (pair x z) (↑T)

lemma Records.sub (d : Records A T x y z) (s : U ⊆ T) : Records A U x y z :=
  ⟨fun _ e => d.left _ (s e),fun _ e => d.middle _ (s e),fun _ e => d.right _ (s e),
    fun _ e => d.apart _ (s e),fun _ e => d.last _ (s e),fun _ e => d.line _ (s e),d.inj.mono s⟩

lemma Records.scales (d : Records A T x y z) :
    ∃ s : P → P → ℝ, (∀ a b, s a b ≠ 0) ∧
      ∀ i ∈ T, s (x i) (z i) • (x i-y i) = z i-y i := by
  have q (a b : P) : ∃ r : ℝ, r ≠ 0 ∧
      ∀ i ∈ T, x i = a → z i = b → r • (x i-y i) = z i-y i := by
    by_cases h : ∃ i ∈ T, x i = a ∧ z i = b
    · obtain ⟨i,hi,rfl,rfl⟩ := h
      obtain ⟨r,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (d.line i hi)
      simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add] at e
      refine ⟨r,?_,?_⟩
      · rintro rfl
        exact d.last i hi (by simpa using e.symm)
      intro j hj l t
      have h := d.inj hj hi (Prod.ext l t)
      subst j
      exact eq_sub_of_add_eq e
    exact ⟨1,one_ne_zero,fun i e f g => (h ⟨i,e,f,g⟩).elim⟩
  choose s w p using q
  exact ⟨s,w,fun i hi => p _ _ i hi rfl rfl⟩

lemma Records.motion (d : Records A T x y z) (f : ∀ i ∈ T, Mobile T x y z (x i)) :
    ∃ s u v g h, Chords A (T.image (pair x z)) s ∧
      Two (T.image (pair x z)) s u v g h ∧ Full (T.image (pair x z)) u v := by
  obtain ⟨s,nz,r⟩ := d.scales
  obtain ⟨u,v,g,h,p,q,a⟩ := simultaneous_motion (T.image x) (show
      ∀ b ∈ T.image x, Mobile T x y z b by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact f _ hi)
  have pre (l b : P) (m : (l,b) ∈ T.image (pair x z)) : ∃ i ∈ T, x i = l ∧ z i = b := by
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    exact ⟨i,hi,Prod.mk.inj e⟩
  refine ⟨s,u,v,g,h,⟨nz,?_,?_,?_,?_⟩,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact d.left _ hi
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact d.right _ hi
  · intro l b m
    obtain ⟨i,hi,rfl,rfl⟩ := pre l b m
    exact d.apart _ hi
  · intro l b m
    obtain ⟨i,hi,rfl,rfl⟩ := pre l b m
    exact ⟨y i,d.middle _ hi,r _ hi⟩
  · intro l b m
    obtain ⟨i,hi,rfl,rfl⟩ := pre l b m
    exact ⟨(hold_iff (d.apart _ hi) (r _ hi)).mpr (p _ hi),
      (hold_iff (d.apart _ hi) (r _ hi)).mpr (q _ hi)⟩
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact a _ (mem_image_of_mem _ hi)

set_option maxHeartbeats 600000 in
theorem mobile_curves (k C : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ D N : ℕ, 0 < D ∧
      ∀ {I : Type} {T : Finset I} {x y z : I → P} {A : Finset P} {n : ℕ},
        N ≤ n → A.card ≤ n → Capped A k → Records A T x y z →
        (∀ i ∈ T, Mobile T x y z (x i)) → n^2 ≤ C*T.card →
        ∃ V ⊆ T, n^2 ≤ D*V.card ∧ ∃ F G : Curve, F ≠ 0 ∧ G ≠ 0 ∧
          F.totalDegree ≤ 6 ∧ G.totalDegree ≤ 6 ∧
          ∀ i ∈ V, value F (x i) = 0 ∧ value G (z i) = 0 := by
  obtain ⟨D,N,dp,both⟩ := both_sextics k C hk cp
  refine ⟨D,N,dp,?_⟩
  intro I T x y z A n big an cap d free mass
  obtain ⟨s,u,v,g,h,graph,o,f⟩ := d.motion free
  obtain ⟨W,ws,w,F,G,nf,ng,fd,gd,t⟩ := both big an cap graph o f
    (by rwa [card_image_of_injOn d.inj])
  let V := T.filter fun i => pair x z i ∈ W
  have cov : W ⊆ V.image (pair x z) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (ws he)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  exact ⟨V,filter_subset ..,w.trans (Nat.mul_le_mul_left _ ((card_le_card cov).trans card_image_le)),
    F,G,nf,ng,fd,gd,fun i he => t (pair x z i) (mem_filter.mp he).2⟩

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.mobile_curves
