import MovingJoins

/-!
# Affine linear factors in two variables
-/

namespace OrchardRoots.Motion
open MvPolynomial
open scoped Classical
noncomputable section

def value (p : Curve) (a : P) := eval (atPt a) p

def aff (a b c : ℝ) : Curve := C a + C b * X 0 + C c * X 1

lemma aff_value (a b c : ℝ) (x : P) :
    value (aff a b c) x = a + b*x.1 + c*x.2 := by
  simp [value,aff,atPt]

lemma aff_deg (a b c : ℝ) : (aff a b c).totalDegree ≤ 1 := by
  refine (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans ?_) ?_)
  · refine max_le (by simp) ((totalDegree_mul ..).trans (by simp))
  exact (totalDegree_mul ..).trans (by simp)

lemma as_aff {f : Curve} (small : f.totalDegree ≤ 1) :
    ∃ a b c, f = aff a b c := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have uu : u ≠ 0 := by simp [u]
  have vv : v ≠ 0 := by simp [v]
  have uv : u ≠ v := by
    intro e
    simpa [u,v] using congrArg (fun g : Fin 2 →₀ ℕ => g 0) e
  refine ⟨coeff 0 f,coeff u f,coeff v f,?_⟩
  ext m
  simp only [aff,coeff_add,coeff_C,coeff_C_mul,coeff_X]
  by_cases a : 0 = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,uu,vv]
  by_cases b : u = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,
      uu.symm,uv.symm]
  by_cases c : v = m
  · subst m; simp [← show u = Finsupp.single 0 1 from rfl,← show v = Finsupp.single 1 1 from rfl,
      vv.symm,uv]
  have hzero : coeff m f = 0 := by
    by_contra h
    have e := (le_totalDegree (mem_support_iff.mpr h)).trans small
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at e
    rcases (show m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 by omega)
      with e0|e1|e2
    · apply a; ext i; fin_cases i <;> simp [e0]
    · apply b; ext i; fin_cases i <;> simp [u,e1]
    · apply c; ext i; fin_cases i <;> simp [v,e2]
  change _ = _ + coeff u f * (if u = m then 1 else 0) + coeff v f * (if v = m then 1 else 0)
  simp [a,b,c,hzero]

lemma prime_linear {f : Curve} (h : f.totalDegree = 1) : Prime f := by
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one h
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  intro z
  have e : f = 0 := by ext m; simpa [z] using hx m
  simp [e] at h

def propTo (q p : Curve) : Prop := ∃ t : ℝ, t ≠ 0 ∧ q = C t * p

lemma prop_dvd {p q : Curve} (edge : p.totalDegree = 1) (short : q.totalDegree ≤ 1)
    (nz : q ≠ 0) (d : p ∣ q) : propTo q p := by
  obtain ⟨r,rfl⟩ := d
  have nr := right_ne_zero_of_mul nz
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul nz) nr,edge] at short
  have e := (totalDegree_eq_zero_iff_eq_C (p := r)).mp (by omega)
  refine ⟨_,?_,(mul_comm p r).trans (congrArg (· * p) e)⟩
  intro h
  rw [h,map_zero] at e
  exact nr e

def edge (x z : P) : Curve := aff (wedge x z) (x.2-z.2) (z.1-x.1)

lemma edge_value (x z y : P) : value (edge x z) y = wedge (x-y) (z-y) := by
  rw [edge,aff_value]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub]
  ring

lemma edge_at_left (x z : P) : value (edge x z) x = 0 := by
  rw [edge_value,sub_self]
  simp [wedge]

lemma edge_at_right (x z : P) : value (edge x z) z = 0 := by
  rw [edge_value,sub_self]
  simp [wedge]

lemma edge_flip (x z : P) : edge z x = -edge x z := by
  unfold edge aff
  rw [show wedge z x = -wedge x z by unfold wedge;ring,
    show z.2-x.2 = -(x.2-z.2) by ring,show x.1-z.1 = -(z.1-x.1) by ring]
  simp only [map_neg]
  ring

lemma edge_degree {x z : P} (h : x ≠ z) : (edge x z).totalDegree = 1 := by
  have small : (edge x z).totalDegree ≤ 1 := aff_deg ..
  by_contra hl
  have hc := (totalDegree_eq_zero_iff_eq_C (p := edge x z)).mp (by omega)
  have van (y : P) : value (edge x z) y = 0 := by
    rw [← edge_at_left x z, hc]
    simp [value]
  have a := van (0,0)
  have b := van (1,0)
  have c := van (0,1)
  simp only [edge,aff_value,mul_zero,mul_one,add_zero] at a b c
  exact h (Prod.ext (by linarith) (by linarith))

lemma edge_prime {x z : P} (h : x ≠ z) : Prime (edge x z) := prime_linear (edge_degree h)

lemma aff_factors {x z : P} (ne : x ≠ z) {a b c : ℝ}
    (l : a+b*x.1+c*x.2 = 0) (r : a+b*z.1+c*z.2 = 0) :
    ∃ t : ℝ, a = t*wedge x z ∧ b = t*(x.2-z.2) ∧ c = t*(z.1-x.1) := by
  by_cases h : x.2-z.2 = 0
  · have k : z.1-x.1 ≠ 0 := sub_ne_zero.mpr fun e => ne (Prod.ext e.symm (sub_eq_zero.mp h))
    refine ⟨c/(z.1-x.1),?_,?_,(div_mul_cancel₀ _ k).symm⟩
    · unfold wedge
      field_simp
      linear_combination z.1*l - x.1*r
    · field_simp
      linear_combination r-l
  refine ⟨b/(x.2-z.2),?_,(div_mul_cancel₀ _ h).symm,?_⟩
  · unfold wedge
    field_simp
    linear_combination x.2*r - z.2*l
  field_simp
  linear_combination l-r

lemma unique_line {x z : P} (ne : x ≠ z) {f : Curve} (nz : f ≠ 0)
    (deg : f.totalDegree ≤ 1) (l : value f x = 0) (r : value f z = 0) :
    propTo f (edge x z) := by
  obtain ⟨a,b,c,rfl⟩ := as_aff deg
  rw [aff_value] at l r
  obtain ⟨t,rfl,rfl,rfl⟩ := aff_factors ne l r
  refine ⟨t,?_,?_⟩
  · rintro rfl
    exact nz (by simp [aff])
  simp only [aff,edge,map_mul]
  ring

lemma value_of_dvd {f g : Curve} {p : P} (h : f ∣ g) (v : value f p = 0) :
    value g p = 0 := by
  obtain ⟨b,rfl⟩ := h
  unfold value at *
  rw [map_mul,v,zero_mul]

lemma split_quadratic {x z : P} {p q : Curve} (pd : p.totalDegree = 1)
    (qn : q ≠ 0) (qd : q.totalDegree ≤ 2) (d : p ∣ q) (ne : x ≠ z)
    (px : value p x ≠ 0) (pz : value p z ≠ 0)
    (qx : value q x = 0) (qz : value q z = 0) :
    propTo q (p * edge x z) := by
  obtain ⟨r,rfl⟩ := d
  have nr := right_ne_zero_of_mul qn
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul qn) nr,pd] at qd
  unfold value at qx qz px pz
  rw [map_mul] at qx qz
  obtain ⟨t,nt,rfl⟩ := unique_line ne nr (by omega)
    ((mul_eq_zero.mp qx).resolve_left px) ((mul_eq_zero.mp qz).resolve_left pz)
  exact ⟨t,nt,by ring⟩

end
end OrchardRoots.Motion
