import Mathlib

/-! Algebra and finite estimates for two genuine direction pencils and actual carrier shapes. -/
namespace PencilConicsRadialShapes

/-- Subtracting the slope of the line of centers leaves a common numerator. -/
theorem slope_from_centers (a b k x y : ℝ) (hx : x ≠ a) :
    (y-(k*a+b))/(x-a)-k=(y-(k*x+b))/(x-a) := by
  field_simp [sub_ne_zero.mpr hx]
  ring

/-- The change between the two slope pairs multiplies both by the same nonzero scalar. -/
theorem common_slope_scale {x a b : ℝ} (ha : x ≠ a) (hb : x ≠ b) (u v : ℝ) :
    (x-a)/(x-b)*(u/(x-a))=u/(x-b) ∧
    (x-a)/(x-b)*(v/(x-a))=v/(x-b) := by
  constructor <;> field_simp [sub_ne_zero.mpr ha,sub_ne_zero.mpr hb]

/-- Two different centers give a nonconstant scale function. -/
theorem distinct_scale {x y a b : ℝ} (hab : a ≠ b) (hx : x ≠ b) (hy : y ≠ b)
    (he : (x-a)/(x-b)=(y-a)/(y-b)) : x=y := by
  have hh := (div_eq_div_iff (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)).mp he
  have hz : (a-b)*(x-y)=0 := by linear_combination hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))

/-- Comparing two active coefficients under a uniform dilation forces the same total degree. -/
theorem homogeneous_degrees {a b t : ℝ} {p q : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : a*(2:ℝ)^p=t*a) (hq : b*(2:ℝ)^q=t*b) : p=q := by
  have u : (2:ℝ)^p=t := by
    apply mul_left_cancel₀ ha
    simpa [mul_comm t a] using hp
  have v : (2:ℝ)^q=t := by
    apply mul_left_cancel₀ hb
    simpa [mul_comm t b] using hq
  exact (pow_right_injective₀ (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)) (u.trans v.symm)

/-- A homogeneous linear relation on adjusted slopes gives a central affine projectivity. -/
theorem fixed_axis_transfer {y z h a b : ℝ} (hb : b ≠ 0) (hr : a*(y-h)+b*(z-h)=0) :
    z=h-(a/b)*(y-h) := by
  field_simp
  linear_combination hr

/-- The indices removable from two six-point conic tests have at least two in common. -/
theorem removable_at_both {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (hs : 4 ≤ S.card) (ht : 4 ≤ T.card) (hu : (S∪T).card ≤ 6) :
    2 ≤ (S∩T).card := by
  have h := Finset.card_union_add_card_inter S T
  omega

/-- The numerator for the product and the sum of the two shifted heights on a cubic fibre. -/
theorem cubic_direction_coordinates (D y z c : ℝ) :
    D*(y-c)*(z-c)=D*(y*z)-c*(D*(y+z))+c^2*D ∧
    D*((y-c)+(z-c))=D*(y+z)-2*c*D := by constructor <;> ring

/-- At an actual alternative on the cubic, evaluating at its height provides the common factor. -/
theorem actual_center_cancellation (A B C x r : ℝ) (hc : A*r^2+B*r+C=0) :
    A*x^2+B*x+C=(x-r)*(A*(x+r)+B) := by linear_combination hc

/-- A bit step shared by both summands and their output is a valid common alternative. -/
theorem extra_step (a z h : ℤ) : (a+h)+z=(a+z)+h ∧ a+(z+h)=(a+z)+h := by
  constructor <;> ring

/-- The gap between an elliptic paraboloid and its chord in direction e. -/
theorem paraboloid_chord (X E R s t : ℝ) :
    (X+s*(2*E+t*R))-(X+2*s*E+s^2*R)=s*(t-s)*R := by ring

/-- Both intermediate lattice stations have exactly the prescribed positive shift. -/
theorem two_levels (j q R : ℝ) :
    j*((j+q)-j)*R=j*q*R ∧ q*((j+q)-q)*R=j*q*R := by constructor <;> ring

/-- Ordered projective shape on the stations K,v,L,a at 0,j,q,j+q. -/
theorem divisor_shape (j q : ℝ) :
    (((j+q)-j)*q)/(j*((j+q)-q))=q^2/j^2 := by
  rw [show (j+q)-j=q by ring, show (j+q)-q=j by ring, sq, sq]

/-- Assigning nonuniform menus at pins costs at most the sum of the local occupancy bounds. -/
theorem pinned_menu_count {ι : Type*} (S : Finset ι) (h m : ℕ) (parts : ι → ℕ)
    (bound : ∀ i ∈ S, parts i ≤ h*m) : ∑ i ∈ S, parts i ≤ S.card*(h*m) := by
  simpa using Finset.sum_le_sum bound

end PencilConicsRadialShapes
