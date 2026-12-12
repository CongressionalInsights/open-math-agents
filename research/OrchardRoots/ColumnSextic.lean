import ChooseFrame
import SexticRatios

/-!
# A sextic through the second endpoints of many of the original chords
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
variable {K : ℕ} {B : Finset P}

lemma keep_columns (d : Chords A E s) (an : A.card ≤ n)
    (mass : n^2 ≤ K*E.card) (ban : 2*K*B.card ≤ n) :
    n^2 ≤ 2*K*(E.filter fun l => l.2 ∉ B).card := by
  let D := E.filter fun l => l.2 ∉ B
  have f : E ⊆ D ∪ (A ×ˢ B) := by
    intro l hl
    by_cases e : l.2 ∈ B
    · exact mem_union_right _ (mem_product.mpr ⟨d.left _ hl,e⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hl,e⟩)
  have w := (card_le_card f).trans (card_union_le ..)
  rw [card_product,mul_comm A.card] at w
  have q := Nat.mul_le_mul_left (2*K) w
  have t : 2*K*(B.card*A.card) ≤ n^2 := by
    rw [←mul_assoc,sq]
    exact Nat.mul_le_mul ban an
  rw [mul_add,mul_assoc 2 K E.card] at q
  change n^2 ≤ 2*K*D.card
  omega

lemma frame_sextic (an : A.card ≤ n) (np : 0 < n) (cap : Capped A k) (hk : 0 < k)
    (d : Chords A E s) (o : Two E s u v g h) (f : Full E u v)
    (bs : B ⊆ A) (bm : B.card = k+3) (fr : Frame A E s n (2*K) B)
    (us : U ⊆ E) (mass : n^2 ≤ K*U.card) (adj : ∀ x ∈ B, ∀ e ∈ U, (x,e.2) ∈ E) :
    ∃ V ⊆ E, n^2 ≤ 2*K*V.card ∧ ∃ G : Curve, G ≠ 0 ∧ G.totalDegree ≤ 6 ∧
      ∀ e ∈ V, value G e.2 = 0 := by
  let X : ↥B → P := Subtype.val
  have ne : Function.Injective X := Subtype.val_injective
  have room : Room X := room_of_cap cap (by simp [bm]) hk ne (fun i => bs i.property)
  let Y := U.image Prod.snd
  have yn : Y.Nonempty := (dense_nonempty np mass).image _
  have p (i : ↥B) (z) (hz : z ∈ Y) : (X i,z) ∈ E := by
    obtain ⟨e,w,rfl⟩ := mem_image.mp hz
    exact adj _ i.property e w
  obtain ⟨G,ng,gd,b⟩ := ratios_or_curve d o f yn ne room p
  rcases b with a|⟨i,j,ij,t,tn,eq⟩
  · exact ⟨U,us,mass.trans (Nat.mul_le_mul_right _ (by omega)),G,ng,gd,
      fun _ e => a _ (mem_image_of_mem _ e)⟩
  let D := matchesAt A E s (X i) (X j) t
  have small : 2*K*D.card ≤ n := le_of_not_ge (fun q =>
    fr _ i.property _ j.property (ne.ne ij) ⟨t,tn,q⟩)
  refine ⟨_,(filter_subset _ U).trans us,keep_columns (d.sub us) an mass small,G,ng,gd,?_⟩
  intro e he
  obtain ⟨eu,off⟩ := mem_filter.mp he
  have ey : e.2 ∈ Y := mem_image_of_mem _ eu
  by_contra h
  exact off (mem_filter.mpr ⟨d.right _ (us eu),p i _ ey,p j _ ey,eq _ ey h⟩)

theorem column_sextic (k C : ℕ) (hk : 0 < k) (cp : 0 < C) :
    ∃ D N : ℕ, 0 < D ∧
      ∀ {A : Finset P} {E : Finset (P × P)} {s : P → P → ℝ} {n : ℕ}
        {u v g h : P → P}, N ≤ n → A.card ≤ n → Capped A k → Chords A E s →
        Two E s u v g h → Full E u v → n^2 ≤ C*E.card →
        ∃ V ⊆ E, n^2 ≤ D*V.card ∧ ∃ G : Curve, G ≠ 0 ∧ G.totalDegree ≤ 6 ∧
          ∀ e ∈ V, value G e.2 = 0 := by
  obtain ⟨K,H,kp,hp,sel⟩ := choose_frame (k+3) C cp
  obtain ⟨N,few⟩ := uncrowded k (2*K) H hk (by positivity) hp
  refine ⟨2*K,max N H,by positivity,?_⟩
  intro A E s n u v g h big an cap d o f mass
  obtain ⟨sn,hn⟩ := max_le_iff.mp big
  obtain ⟨B,bs,bm,fr,U,us,q,c⟩ := sel hn an d mass (few sn an cap d)
  exact frame_sextic an (hp.trans_le hn) cap hk d o f bs bm fr us q c

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.column_sextic
