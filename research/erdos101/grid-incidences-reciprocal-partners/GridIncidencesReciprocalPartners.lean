import Mathlib

/-! Algebra of the marked-point cubic test and finite counting lemmas for two reciprocal witnesses. -/
namespace GridIncidencesReciprocalPartners

def rowForm (a b x y z : ℝ) := x*(z-a*y)*(x-z+b*y)
def columnForm (c d x y z : ℝ) := y*(z-c*x)*(y-z+d*x)

def rayNumerator (a b c x y z : ℝ) :=
  c*x*(x-z) + a*b*y*(z-y) + (-a*b*c+a*c-a+b*c)*x*y

def comparison (a b c A B C x y z : ℝ) :=
  (C*x-z)*rayNumerator a b c x y z - (c*x-z)*rayNumerator A B C x y z

/-- The two lines defining the actual alternative point V both contain this representative. -/
theorem alternative_coordinates (x y z s t : ℝ) :
    s*(t*(z-y))-t*(s*(z-y))=0 ∧
    (z-y)*((t-s)*x)+x*(s*(z-y))-x*(t*(z-y))=0 := by constructor <;> ring

/-- The direction [s:t] can be any observed third mark's ray, including s=0. -/
theorem marked_incidence_factor (a b c d x y z s t : ℝ) :
    rowForm a b ((t-s)*x) (s*(z-y)) (t*(z-y))*columnForm c d x y z -
    columnForm c d ((t-s)*x) (s*(z-y)) (t*(z-y))*rowForm a b x y z =
    x*(t-s)*(y-z)*(t*y-s*z)*(d*x+y-z)*
      (t*(c*x-z)*(x+y-z)-s*rayNumerator a b c x y z) := by
  unfold rowForm columnForm rayNumerator
  ring

/-- A successful observed test off the exceptional lines predicts the target ray. -/
theorem successful_ray {a b c d x y z s t : ℝ}
    (regular : x*(t-s)*(y-z)*(t*y-s*z)*(d*x+y-z) ≠ 0)
    (hit : rowForm a b ((t-s)*x) (s*(z-y)) (t*(z-y))*columnForm c d x y z -
      columnForm c d ((t-s)*x) (s*(z-y)) (t*(z-y))*rowForm a b x y z = 0) :
    s*rayNumerator a b c x y z = t*(c*x-z)*(x+y-z) := by
  rw [marked_incidence_factor] at hit
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hit).resolve_left regular)).symm

/-- Different anchor rays cannot both predict [0:1] off the fixed lines. -/
theorem finite_shared_ray {c C x y z t : ℝ} (ht : t ≠ 0) (hx : x ≠ 0)
    (hD : x+y-z ≠ 0) (hc : C ≠ c)
    (first : t*(c*x-z)*(x+y-z)=0) (second : t*(C*x-z)*(x+y-z)=0) : False := by
  have h₁ := (mul_eq_zero.mp ((mul_eq_zero.mp first).resolve_right hD)).resolve_left ht
  have h₂ := (mul_eq_zero.mp ((mul_eq_zero.mp second).resolve_right hD)).resolve_left ht
  apply (mul_ne_zero (sub_ne_zero.mpr hc) hx)
  linear_combination h₂ - h₁

/-- Two predictors matching the same observed ray give a homogeneous cubic in Z alone. -/
theorem common_hit {a b c A B C x y z s t : ℝ} (hs : s ≠ 0)
    (first : s*rayNumerator a b c x y z = t*(c*x-z)*(x+y-z))
    (second : s*rayNumerator A B C x y z = t*(C*x-z)*(x+y-z)) :
    comparison a b c A B C x y z = 0 := by
  apply (mul_eq_zero.mp (show s*comparison a b c A B C x y z=0 by
    unfold comparison
    linear_combination (C*x-z)*first - (c*x-z)*second)).resolve_left hs

/-- A second finite difference detects a nonzero coefficient on the old ray z=c x. -/
theorem ray_difference (a b c A B C : ℝ) :
    comparison a b c A B C 1 1 c + comparison a b c A B C 1 (-1) c -
    2*comparison a b c A B C 1 0 c = -2*(C-c)*a*b := by
  unfold comparison rayNumerator
  ring

theorem cubic_nonzero (a b c A B C : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : C ≠ c) :
    ∃ y : ℝ, comparison a b c A B C 1 y c ≠ 0 := by
  by_contra! h
  have diff := ray_difference a b c A B C
  simp only [h, mul_zero, add_zero, sub_zero] at diff
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hc)) ha) hb) diff.symm

/-- A hereditary lower bound on successful triangles persists when the triangle
is indexed by a side different from the one that carries its forbidden list. -/
theorem deficient_roots {ι : Type*} [DecidableEq ι] (roots : Finset ι)
    (degree : ι → ℕ) (cutoff budget : ℕ)
    (lower : ∀ s ⊆ roots, budget ≤ s.card → cutoff*s.card < ∑ p ∈ s, degree p) :
    (roots.filter (fun p => degree p ≤ cutoff)).card < budget := by
  classical
  by_contra! many
  let bad := roots.filter (fun p => degree p ≤ cutoff)
  have more := lower bad (Finset.filter_subset _ _) many
  have upper : ∑ p ∈ bad, degree p ≤ ∑ _p ∈ bad, cutoff :=
    Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
  simp only [Finset.sum_const, nsmul_eq_mul] at upper
  rw [Nat.mul_comm cutoff] at more
  exact (not_lt_of_ge upper) more

/-- Once the shared genuine line is fixed, the two outside extensions can be chosen independently. -/
theorem reciprocal_extensions {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (roots : Finset ι) (left : ι → Finset α) (right : ι → Finset β) (u v : ℕ)
    (hl : ∀ p ∈ roots, u ≤ (left p).card) (hr : ∀ p ∈ roots, v ≤ (right p).card) :
    roots.card*(u*v) ≤ ∑ p ∈ roots, ((left p) ×ˢ (right p)).card := by
  classical
  calc
    _ = ∑ _p ∈ roots, u*v := by simp
    _ ≤ _ := Finset.sum_le_sum fun p hp => by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (hl p hp) (hr p hp)

/-- The two projections can lose different roots. Their surviving Cartesian products
give a lower bound for the full count of reciprocal extension pairs. -/
theorem reciprocal_count {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (roots : Finset ι) (left : ι → Finset α) (right : ι → Finset β) (u v b₁ b₂ : ℕ)
    (hl : (roots.filter (fun p => (left p).card < u)).card ≤ b₁)
    (hr : (roots.filter (fun p => (right p).card < v)).card ≤ b₂) :
    (roots.card-(b₁+b₂))*(u*v) ≤ ∑ p ∈ roots, ((left p) ×ˢ (right p)).card := by
  classical
  let l := roots.filter (fun p => (left p).card < u)
  let r := roots.filter (fun p => (right p).card < v)
  let good := roots \ (l ∪ r)
  have size : roots.card-(b₁+b₂) ≤ good.card := by
    exact (Nat.sub_le_sub_left ((Finset.card_union_le l r).trans (Nat.add_le_add hl hr)) _).trans
      (Finset.le_card_sdiff (l ∪ r) roots)
  have h₁ (p) (hp : p ∈ good) : u ≤ (left p).card := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_left r
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩))
  have h₂ (p) (hp : p ∈ good) : v ≤ (right p).card := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_union_right l
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩))
  exact (Nat.mul_le_mul_right _ size).trans ((reciprocal_extensions good left right u v h₁ h₂).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)))

end GridIncidencesReciprocalPartners
