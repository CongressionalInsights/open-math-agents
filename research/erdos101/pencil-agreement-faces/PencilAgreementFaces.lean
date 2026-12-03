import Mathlib
import FormalConjectures.GreensOpenProblems.«69»

/-! Supporting facts for agreement of cubic pencils and synchronized four-line ratios. -/
namespace PencilAgreementFaces

/-- A pencil has a member through every mark in a second set precisely when
all its two-by-two evaluation minors there vanish, including the all-zero case. -/
theorem pencil_minors {ι : Type*} (s : Set ι) (f g : ι → ℝ) :
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ s, a*f x+b*g x=0) ↔
      ∀ x ∈ s, ∀ y ∈ s, f x*g y-g x*f y=0 := by
  constructor
  · rintro ⟨a,b,hab,h⟩ x hx y hy
    rcases hab with ha | hb
    · apply (mul_eq_zero.mp (show a*(f x*g y-g x*f y)=0 by
        linear_combination g y*h x hx-g x*h y hy)).resolve_left ha
    · apply (mul_eq_zero.mp (show b*(f x*g y-g x*f y)=0 by
        linear_combination f x*h y hy-f y*h x hx)).resolve_left hb
  · intro h
    by_cases existsRow : ∃ x ∈ s, f x ≠ 0 ∨ g x ≠ 0
    · obtain ⟨x,hx,hfg⟩ := existsRow
      refine ⟨-g x,f x,?_,?_⟩
      · rcases hfg with hf | hg
        · exact Or.inr hf
        · exact Or.inl (neg_ne_zero.mpr hg)
      · intro y hy
        linear_combination h x hx y hy
    · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
      intro x hx
      have hf : f x=0 := by
        by_contra hn
        exact existsRow ⟨x,hx,Or.inl hn⟩
      simp [hf]

/-- A compatible pair yields the original cubic predicate on both marked sets. -/
theorem union_onCubic (s t : Finset (ℝ × ℝ)) (f g : MvPolynomial (Fin 2) ℝ)
    (indep : ∀ a b : ℝ, a • f+b • g=0 → a=0 ∧ b=0)
    (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (ev : ∀ p ∈ s, MvPolynomial.eval ![p.1,p.2] f=0 ∧ MvPolynomial.eval ![p.1,p.2] g=0)
    (minors : ∀ p ∈ t, ∀ q ∈ t,
      MvPolynomial.eval ![p.1,p.2] f * MvPolynomial.eval ![q.1,q.2] g -
      MvPolynomial.eval ![p.1,p.2] g * MvPolynomial.eval ![q.1,q.2] f=0) :
    Green69.OnCubic (s ∪ t) := by
  classical
  obtain ⟨a,b,hab,h⟩ := (pencil_minors (↑t : Set (ℝ × ℝ))
    (fun p => MvPolynomial.eval ![p.1,p.2] f) (fun p => MvPolynomial.eval ![p.1,p.2] g)).2 minors
  refine ⟨a • f+b • g, ?_, (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_smul_le a f).trans df)
        ((MvPolynomial.totalDegree_smul_le b g).trans dg)), ?_⟩
  · intro z
    obtain ⟨ha,hb⟩ := indep a b z
    exact hab.elim (fun hn => hn ha) (fun hn => hn hb)
  · intro p hp
    rcases Finset.mem_union.mp hp with hs | ht
    · obtain ⟨hf,hg⟩ := ev p hs
      simp [MvPolynomial.smul_eq_C_mul,hf,hg]
    · simpa [MvPolynomial.smul_eq_C_mul] using h p ht

/-- A transversal meeting two lines at independent points stays in their joint span. -/
theorem transversal_in_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B T : Submodule ℝ V) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (ht : T = Submodule.span ℝ ({a,b} : Set V)) : T ≤ A ⊔ B := by
  rw [ht, Submodule.span_le]
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact (show A ≤ A ⊔ B from le_sup_left) ha
  · have eq : v=b := Set.mem_singleton_iff.mp hv
    exact eq ▸ (show b ∈ A ⊔ B from (show B ≤ A ⊔ B from le_sup_right) hb)

/-- Jensen's lower bound from nonnegative degree variance and the common-neighbor budget. -/
theorem concurrency_budget {l d h r : ℝ} (hl : 1 < l)
    (budget : l*d^2-l*d ≤ l*(l-1)*(h+r)) : d*(d-1)/(l-1)-h ≤ r := by
  have hpos : 0 < l-1 := by linarith
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hpos).mpr
  have t : l*(d*(d-1)) ≤ l*((r+h)*(l-1)) := by linarith only [budget, show l*(d*(d-1))=l*d^2-l*d by ring, show l*((r+h)*(l-1))=l*(l-1)*(h+r) by ring]
  exact le_of_mul_le_mul_left t (by linarith : 0 < l)

/-- Edge scales on four vertices give one alternating identity on the four faces. -/
theorem tetrahedron (ab ac ad bc bd cd : ℝˣ) :
    (ab*bc/ac)*(ac*cd/ad)=(ab*bd/ad)*(bc*cd/bd) := by
  apply Units.ext
  push_cast
  field_simp

/-- The fourth face is forced while the other three can be freely prescribed. -/
theorem realize_faces (u v w : ℝˣ) :
    ∃ ab ac ad bc bd cd : ℝˣ, ab*bc/ac=u ∧ ab*bd/ad=v ∧ ac*cd/ad=w ∧ bc*cd/bd=u*w/v := by
  exact ⟨1,1,1,u,v,w,by simp,by simp,by simp,rfl⟩

/-- Normalizing by template coefficients separates the edge part from the choice of witnesses. -/
theorem switched_face (a b c x y z : ℝˣ) : (a*x)*(b*y)/(c*z)=(a*b/c)*(x*y/z) := by
  apply Units.ext
  push_cast
  field_simp

/-- For two finite endpoint lists and a fixed pair of base endpoints, distinct
ratios permit at most the product of the two list sizes to be covered. -/
theorem injective_menu_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u w : Finset ℚ) (ratio : ι → ℚ) (inj : Set.InjOn ratio ↑s)
    (covered : ∀ i ∈ s, ∃ a ∈ u, ∃ b ∈ w, ratio i=a*b) : s.card ≤ u.card*w.card := by
  classical
  let vals := (u ×ˢ w).image (fun p => p.1*p.2)
  have sub : s.image ratio ⊆ vals := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,ha,b,hb,eq⟩ := covered i hi
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,eq.symm⟩
  calc
    s.card = (s.image ratio).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ vals.card := Finset.card_le_card sub
    _ ≤ (u ×ˢ w).card := Finset.card_image_le
    _ = u.card*w.card := Finset.card_product _ _

/-- A set of at most t template carriers at a vertex offers at most t²
possible face ratios, even when the image depends on both neighboring labels. -/
theorem template_menu {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (carriers : Finset ι) (middle : ι → α) (last : ι → β) (face : α → β → ℝ) :
    ∃ menu : Finset ℝ, menu.card ≤ carriers.card^2 ∧
      ∀ a ∈ carriers, ∀ b ∈ carriers, face (middle a) (last b) ∈ menu := by
  classical
  refine ⟨(carriers ×ˢ carriers).image (fun u => face (middle u.1) (last u.2)), ?_, ?_⟩
  · calc
      _ ≤ (carriers ×ˢ carriers).card := Finset.card_image_le
      _ = carriers.card^2 := by rw [Finset.card_product, pow_two]
  · intro a ha b hb
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩

/-- Counting ordered pairs of incident edges by variance gives the finite
lower bound used in the pencil graph. -/
theorem degree_variance {ι : Type*} (s : Finset ι) (deg : ι → ℝ) (d : ℝ)
    (avg : ∑ i ∈ s, deg i = s.card*d) :
    (s.card:ℝ)*d*(d-1) ≤ ∑ i ∈ s, deg i*(deg i-1) := by
  have h := Finset.sum_nonneg (s:=s) (fun i _ => sq_nonneg (deg i-d))
  have ident (i : ι) : (deg i-d)^2 = deg i*(deg i-1)+(1-2*d)*deg i+d^2 := by ring
  simp only [ident, Finset.sum_add_distrib, ← Finset.mul_sum, avg, Finset.sum_const,
    nsmul_eq_mul] at h
  nlinarith

end PencilAgreementFaces
