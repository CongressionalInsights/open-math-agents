import Mathlib

/-! Algebraic and finite portions of the fixed-pair grid and per-carrier incidence arguments. -/
namespace PinnedGridsCarrierSpectra

/-- The two split cubics in the coordinates fixed by the five common marks. -/
theorem linked_products (x y z a b c d : ℝ) :
    x*(z-a*y)*(x-z+b*y)=x*z*(x-z)+x*y*((-a)*x+(-a*b)*y+(a+b)*z) ∧
    y*(z-c*x)*(y-z+d*x)=y*z*(y-z)+x*y*((-c*d)*x+(-c)*y+(c+d)*z) := by
  constructor <;> ring

/-- Both row and column product parameters lie on their respective split quadrics. -/
theorem split_quadrics (a b c d : ℝ) :
    (-a*b)=(-a)*((-a)+(a+b)) ∧ (-c*d)=(-c)*((-c)+(c+d)) := by
  constructor <;> ring

/-- The two skew-anchor restrictions in the first exceptional three-space. -/
theorem first_secant_difference (u v a a₀ c c₀ : ℝ) (ha : a≠0) (hb : a₀≠0)
    (hc : c≠0) (hd : c₀≠0) :
    (1-u/(a*a₀))-(1+v/(c*c₀))= -(u*c*c₀+v*a*a₀)/(a*a₀*c*c₀) := by
  field_simp
  ring

/-- The determinant of the two chord directions in the second exceptional three-space. -/
theorem second_secant_minor (u v a b c d : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hd : d≠0) : 1-(u/(a*b))*(v/(c*d))=(a*b*c*d-u*v)/(a*b*c*d) := by
  field_simp

/-- A constant value of (1-a)(1-c) puts the actual alternative mark U on a fixed line. -/
theorem alternative_line (a b c u h : ℝ) (hu : b*(1-a)=u) (hh : (1-a)*(1-c)=h) :
    u*(c-1) = -h*b := by
  rw [← hu, ← hh]
  ring

/-- Counting all length-two paths except those on one common cubic. -/
theorem clique_size {m d r cap : ℝ} (hd : 0<d)
    (stars : d*(d-1) ≤ 6*cap*(m-1)+(r-2)*d) : d+1-6*cap*(m-1)/d ≤ r := by
  apply (mul_le_mul_iff_left₀ hd).mp
  field_simp
  nlinarith

/-- Arbitrary lists at each PAIR of endpoints reduce to three index choices
when the two anchors are fixed. -/
theorem pair_menu_absorption (one two three : ℝˣ) :
    one/one=1 ∧ (one*two/three)/one=two/three := by
  constructor <;> apply Units.ext <;> push_cast <;> field_simp

/-- The chord of the two actual mates has this displacement in the chart with
its base line at infinity. -/
theorem mate_chord {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q i j : V) (s t : ℝ) : (q+s • i)-(q+t • j)=s • i-t • j := by abel

/-- Signed homogeneous coefficient of the mate-chord direction on the base. -/
theorem intercept_value (s t b : ℝˣ) : (1/s)*t/b= -((-t/s)/b) := by
  apply Units.ext
  push_cast
  field_simp

/-- The slope of an outer edge is a strict convex average of the two inner slopes. -/
theorem outer_slope (x y : ℝ) (hx : 0<x) (hy : 0<y) (u v : ℝ) :
    (x*u+y*v)/(x+y)=(x/(x+y))*u+(y/(x+y))*v ∧ 0<x/(x+y) ∧ x/(x+y)<1 := by
  have h : 0<x+y := by linarith
  constructor
  · field_simp
  · exact ⟨div_pos hx h,(div_lt_one h).2 (by linarith)⟩

/-- On a Euclidean sphere, a strict convex average with the same squared
norm forces equality of every coordinate of the two slopes. -/
theorem sphere_chord {ι : Type*} [Fintype ι] (u v : ι → ℝ) {s : ℝ}
    (hs : 0<s) (ht : s<1) (ends : ∑ i, (u i)^2 = ∑ i, (v i)^2)
    (mid : ∑ i, ((1-s)*u i+s*v i)^2 = ∑ i, (u i)^2) : u=v := by
  classical
  have id (i : ι) : s*(1-s)*(u i-v i)^2 =
      (1-s)*(u i)^2+s*(v i)^2-((1-s)*u i+s*v i)^2 := by ring
  have zero : ∑ i, s*(1-s)*(u i-v i)^2 = 0 := by
    simp only [id, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mid, ends]
    ring
  have pos : 0<s*(1-s) := mul_pos hs (sub_pos.mpr ht)
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg pos.le (sq_nonneg (u j-v j)))).mp zero i (Finset.mem_univ i)
  have vzero := (mul_eq_zero.mp h).resolve_left pos.ne'
  nlinarith [vzero, sq_nonneg (u i-v i)]

private abbrev P3 := ℤ × ℤ × ℤ
private def det (p q r : P3) : ℤ :=
  p.1*(q.2.1*r.2.2-q.2.2*r.2.1)+p.2.1*(q.2.2*r.1-q.1*r.2.2)+p.2.2*(q.1*r.2.1-q.2.1*r.1)

private def sample : List P3 :=
  [(0,1,-2), (0,1,-1), (0,2,-1), (0,2,1),
   (1,-2,-2), (1,-2,-1), (1,-2,0), (1,-2,1),
   (1,-1,-2), (1,-1,0), (1,-1,2), (1,0,-2),
   (1,0,2), (1,1,1), (1,1,2), (1,2,-2),
   (1,2,-1), (1,2,0), (1,2,2), (2,-2,-1),
   (2,-1,-2), (2,-1,0), (2,-1,1), (2,-1,2),
   (2,0,-1), (2,0,1), (2,1,-2), (2,1,-1),
   (2,1,1), (2,1,2), (2,2,-1), (2,2,1)]

private def pairLoads : List P3 → List ℕ
  | [] => []
  | p::rest => rest.map (fun q => (sample.filter (fun r => det p q r == 0)).length) ++ pairLoads rest

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
/-- A separate radius-three selection reproduces the 32/33 parameters. The
496 actual pairs include precisely 198 on four-point lines. -/
theorem radius_three_counts : sample.length=32 ∧
    (sample.all (fun v => v.1+5*v.2.1+25*v.2.2 != 0))=true ∧
    (pairLoads sample).length=496 ∧ ((pairLoads sample).all (· ≤ 4))=true ∧
    ((pairLoads sample).filter (· == 4)).length=198 ∧ 198/6=33 := by decide

end PinnedGridsCarrierSpectra
