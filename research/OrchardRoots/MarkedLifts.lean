import DirectionBound

/-!
# Bringing spatial directions back to marked points in the plane
-/
namespace OrchardRoots.Spatial
open Finset
open scoped Classical
noncomputable section

def weighted (s : Plane → ℝ) (x : Plane) : Space := s x • lift x

lemma weighted_injective {A : Finset Plane} {s : Plane → ℝ} (ns : ∀ x ∈ A, s x ≠ 0) :
    Set.InjOn (weighted s) (↑A) := by
  intro x hx y _ e
  have a : s x = s y := by simpa [weighted,lift] using congrArg Prod.fst e
  have b : s x • x = s y • y := congrArg Prod.snd e
  rw [← a] at b
  have r : s x • (x-y) = 0 := by rw [smul_sub,b,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp r).resolve_left (ns x hx))

/-- A projective lift of a collinear triple projects back to an affine line. -/
lemma project {x y z : Plane} {s : Plane → ℝ} {t : ℝ} (ns : s z ≠ 0)
    (e : weighted s z = weighted s x + t • (weighted s y - weighted s x)) :
    ∃ v : ℝ, z = x + v • (y-x) := by
  have a : s z = s x + t*(s y-s x) := by
    simpa [weighted,lift] using congrArg Prod.fst e
  have b : s z • z = s x • x + t • (s y • y-s x • x) := congrArg Prod.snd e
  have w : s z • (z-x) = (t*s y) • (y-x) := by
    rw [smul_sub,b,a]
    module
  refine ⟨(s z)⁻¹*(t*s y),?_⟩
  rw [mul_smul,← w,inv_smul_smul₀ ns]
  module

lemma reparametrize {V : Type*} [AddCommGroup V] [Module ℝ V] {x y z p v : V}
    (ne : x ≠ y) {s t u : ℝ} (a : x = p + s • v)
    (b : y = p + t • v) (c : z = p + u • v) :
    ∃ r : ℝ, z = x + r • (y-x) := by
  have h : t-s ≠ 0 := sub_ne_zero.mpr (fun h => ne (by rw [a,b,h]))
  refine ⟨(u-s)/(t-s),?_⟩
  have e : y-x = (t-s) • v := by rw [a,b]; module
  rw [e,← mul_smul,div_mul_cancel₀ _ h,a,c]
  module

theorem lift_cap {A : Finset Plane} {s : Plane → ℝ} {k : ℕ} (hk : 0 < k)
    (cap : Capped A k) (ns : ∀ x ∈ A, s x ≠ 0) :
    Capped (A.image (weighted s)) k := by
  intro T sub p v line
  let X := A.filter fun x => weighted s x ∈ T
  have size : T.card ≤ X.card := by
    apply card_le_card_of_surjOn (weighted s)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hy)
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  by_cases tiny : T.card ≤ 1
  · exact tiny.trans hk
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ((not_le.mp tiny).trans_le size)
  obtain ⟨ax,tx⟩ := mem_filter.mp hx
  obtain ⟨ay,ty⟩ := mem_filter.mp hy
  have diff : weighted s x ≠ weighted s y := fun e => ne (weighted_injective ns ax ay e)
  refine size.trans (cap X (filter_subset ..) x (y-x) ?_)
  intro z hz
  obtain ⟨az,tz⟩ := mem_filter.mp hz
  obtain ⟨_,a⟩ := line _ tx
  obtain ⟨_,b⟩ := line _ ty
  obtain ⟨_,c⟩ := line _ tz
  obtain ⟨_,e⟩ := reparametrize diff a b c
  exact project (ns z az) e

/-- Equality of the two scaled displacements puts the middle mark
in the projective direction of the difference of the lifts. -/
lemma weighted_edge {A : Finset Plane} {s t : Plane → ℝ} {x z y : Plane}
    (ax : x ∈ A) (az : z ∈ A) (ay : y ∈ A) (ne : x ≠ z) (sx : s x ≠ 0)
    (eq : s x • (x-y) = t z • (z-y)) :
    (weighted s x,weighted t z) ∈ edges (A.image (weighted s)) (A.image (weighted t)) A := by
  have nz : s x - t z ≠ 0 := by
    intro e
    have d : s x • (x-z) = 0 := by
      rw [← sub_eq_zero.mp e] at eq
      rw [show x-z = (x-y)-(z-y) by module,smul_sub,eq,sub_self]
    exact ne (sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left sx))
  have h : (weighted s x).1 - (weighted t z).1 = s x - t z := by simp [weighted,lift]
  have d : (weighted s x).2 - (weighted t z).2 = (s x - t z) • y := by
    change s x • x - t z • z = _
    linear_combination (norm := module) eq
  have e : dir (weighted s x) (weighted t z) = y := by
    rw [dir,h,d,inv_smul_smul₀ nz]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ax,mem_image_of_mem _ az⟩,
    sub_ne_zero.mp ?_,?_⟩
  · rwa [h]
  · rw [e]
    exact ay

/-- A set of ordered endpoint pairs with separated weights. -/
def agreements (A : Finset Plane) (s t : Plane → ℝ) : Finset (Plane × Plane) :=
  (A ×ˢ A).filter fun xz => xz.1 ≠ xz.2 ∧
    ∃ y ∈ A, s xz.1 • (xz.1-y) = t xz.2 • (xz.2-y)

theorem agreement_bound {A : Finset Plane} {s t : Plane → ℝ}
    (ns : ∀ x ∈ A, s x ≠ 0) (nt : ∀ x ∈ A, t x ≠ 0) :
    (agreements A s t).card ≤ (edges (A.image (weighted s)) (A.image (weighted t)) A).card := by
  refine card_le_card_of_injOn (fun xz => (weighted s xz.1,weighted t xz.2)) ?_ ?_
  · intro a ha
    obtain ⟨mem,ne,y,ay,eq⟩ := mem_filter.mp ha
    obtain ⟨ax,az⟩ := mem_product.mp mem
    exact weighted_edge ax az ay ne (ns _ ax) eq
  intro a ha b hb e
  obtain ⟨ax,az⟩ := mem_product.mp (mem_filter.mp ha).1
  obtain ⟨bx,bz⟩ := mem_product.mp (mem_filter.mp hb).1
  exact Prod.ext (weighted_injective ns ax bx (congrArg Prod.fst e))
    (weighted_injective nt az bz (congrArg Prod.snd e))

end
end OrchardRoots.Spatial
