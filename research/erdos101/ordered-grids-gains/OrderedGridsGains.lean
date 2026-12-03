import Mathlib
import FormalConjectures.GreensOpenProblems.«69»

/-! Supporting results for convex-layer cubic pencils and mixed triangle ratios. -/

namespace OrderedGridsGains

open scoped Classical

/-- Linearizing the extremal bound on each small box before summing it. -/
theorem sum_box_bound {ι : Type*} (boxes : Finset ι) (e v : ι → ℝ)
    (ε m c : ℝ) (he : 0 ≤ ε)
    (hn : ∀ i ∈ boxes, 0 ≤ v i) (hv : ∀ i ∈ boxes, v i ≤ 3*m)
    (h : ∀ i ∈ boxes, e i ≤ ε*(v i)^2+c*v i) :
    (∑ i ∈ boxes, e i) ≤ (3*ε*m+c)*(∑ i ∈ boxes, v i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ab := mul_nonneg (mul_nonneg he (hn i hi)) (sub_nonneg.mpr (hv i hi))
  nlinarith [h i hi]

/-- Two generators of a pencil always admit a nonzero coefficient pair
vanishing at one prescribed evaluation. -/
theorem pencil_through_extra (f g : ℝ) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*f+b*g=0 := by
  by_cases h : f = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
  · exact ⟨g,-f,Or.inr (neg_ne_zero.mpr h),by ring⟩

/-- Two independent cubics through a marked base allow an arbitrary extra
mark in the exact predicate used by the original Green problem. -/
theorem onCubic_of_pencil (s : Finset (ℝ × ℝ)) (x : ℝ × ℝ)
    (f g : MvPolynomial (Fin 2) ℝ)
    (independent : ∀ a b : ℝ, a • f + b • g = 0 → a=0 ∧ b=0)
    (df : f.totalDegree ≤ 3) (dg : g.totalDegree ≤ 3)
    (base : ∀ p ∈ s, MvPolynomial.eval ![p.1,p.2] f=0 ∧ MvPolynomial.eval ![p.1,p.2] g=0) :
    Green69.OnCubic (insert x s) := by
  classical
  obtain ⟨a,b,nonzero,hx⟩ := pencil_through_extra
    (MvPolynomial.eval ![x.1,x.2] f) (MvPolynomial.eval ![x.1,x.2] g)
  refine ⟨a • f+b • g, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨ha,hb⟩ := independent a b h
    exact nonzero.elim (fun h => h ha) (fun h => h hb)
  · exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_smul_le a f).trans df)
        ((MvPolynomial.totalDegree_smul_le b g).trans dg))
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hs
    · simpa [MvPolynomial.smul_eq_C_mul] using hx
    · obtain ⟨hf,hg⟩ := base p hs
      simp [MvPolynomial.smul_eq_C_mul, hf, hg]

/-- A nine-mark base covered by two triples of lines gives a ten-mark
cubic witness. A point on just the row product and one on just the column
product certify their independence. -/
theorem grid_tenth (s : Finset (ℝ × ℝ)) (x r c : ℝ × ℝ) (hx : x ∉ s) (size : s.card=9)
    (row col : Fin 3 → MvPolynomial (Fin 2) ℝ)
    (dr : ∀ i, (row i).totalDegree ≤ 1) (dc : ∀ i, (col i).totalDegree ≤ 1)
    (atBase : ∀ p ∈ s,
      (∃ i, MvPolynomial.eval ![p.1,p.2] (row i)=0) ∧
      (∃ i, MvPolynomial.eval ![p.1,p.2] (col i)=0))
    (rowOnly : (∃ i, MvPolynomial.eval ![r.1,r.2] (row i)=0) ∧
                  ∀ i, MvPolynomial.eval ![r.1,r.2] (col i)≠0)
    (colOnly : (∃ i, MvPolynomial.eval ![c.1,c.2] (col i)=0) ∧
                  ∀ i, MvPolynomial.eval ![c.1,c.2] (row i)≠0) :
    (insert x s).card=10 ∧ Green69.OnCubic (insert x s) := by
  classical
  have degree (f : Fin 3 → MvPolynomial (Fin 2) ℝ) (h : ∀ i, (f i).totalDegree ≤ 1) :
      (∏ i, f i).totalDegree ≤ 3 := by
    apply (MvPolynomial.totalDegree_finsetProd Finset.univ f).trans
    calc
      _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum (fun i _ => h i)
      _ = 3 := by simp
  have vanish (f : Fin 3 → MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ)
      (h : ∃ i, MvPolynomial.eval ![p.1,p.2] (f i)=0) :
      MvPolynomial.eval ![p.1,p.2] (∏ i, f i)=0 := by
    obtain ⟨i, hi⟩ := h
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have nonvanish (f : Fin 3 → MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ)
      (h : ∀ i, MvPolynomial.eval ![p.1,p.2] (f i)≠0) :
      MvPolynomial.eval ![p.1,p.2] (∏ i, f i)≠0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)
  refine ⟨by simp [hx,size], onCubic_of_pencil s x (∏ i, row i) (∏ i, col i) ?_
    (degree row dr) (degree col dc) ?_⟩
  · intro a b eq
    have hr := congrArg (MvPolynomial.eval ![r.1,r.2]) eq
    have hc := congrArg (MvPolynomial.eval ![c.1,c.2]) eq
    have h₁ := vanish row r rowOnly.1
    have h₂ := vanish col c colOnly.1
    simp only [MvPolynomial.smul_eq_C_mul, map_add, map_mul, MvPolynomial.eval_C,
      h₁, h₂, mul_zero, add_zero, zero_add, map_zero] at hr hc
    exact ⟨(mul_eq_zero.mp hc).resolve_right (nonvanish row c colOnly.2),
      (mul_eq_zero.mp hr).resolve_right (nonvanish col r rowOnly.2)⟩
  · intro p hp
    exact ⟨vanish row p (atBase p hp).1, vanish col p (atBase p hp).2⟩

/-- Two nonproportional evaluated pencil parameters cannot belong to a common member. -/
theorem distinct_pencil_members {u v f g h j : ℝ} (coeff : u ≠ 0 ∨ v ≠ 0)
    (first : u*f+v*g=0) (second : u*h+v*j=0) : f*j-g*h=0 := by
  rcases coeff with hu | hv
  · apply (mul_eq_zero.mp (show u*(f*j-g*h)=0 by linear_combination j*first-g*second)).resolve_left hu
  · apply (mul_eq_zero.mp (show v*(f*j-g*h)=0 by linear_combination f*second-h*first)).resolve_left hv

/-- Each complex singular pencil member costs at most the maximum singular support. -/
theorem exceptional_marks {ι : Type*} (members : Finset ι) (support : ι → ℕ)
    (m : ℕ) (hs : ∀ x ∈ members, support x ≤ m) (hc : members.card ≤ 12) :
    (∑ x ∈ members, support x) ≤ 12*m := by
  calc
    _ ≤ members.card*m := by simpa using Finset.sum_le_sum hs
    _ ≤ _ := Nat.mul_le_mul_right m hc

/-- Multiplicative edge ratios are invariant under a change of vertex representatives. -/
theorem gauge_triangle (d b a x y z : ℝˣ) :
    (d*x/y)*(b*y/z)/(a*x/z)=d*b/a := by
  apply Units.ext
  push_cast
  field_simp

/-- The second scaled coefficient on a true record is supplied by three mixed triangles. -/
theorem anchored_coefficients (d qr pc qc ar ac aq : ℝˣ) :
    let t₁ := d*qc/pc
    let t₂ := aq*qr/ar
    let t₃ := aq*qc/ac
    d*(1/pc)/(1/qc)=t₁ ∧ (d*qr)*(1/pc)/(ar/ac)=t₁*t₂/t₃ := by
  dsimp
  constructor <;> apply Units.ext <;> push_cast <;> field_simp

/-- Absorb the two variable endpoint factors into the corresponding lifted marks. -/
theorem endpoint_products (up wc ua wr va vc : ℝˣ) :
    (up*wc)/up=wc ∧ ((up*wc)*(ua*wr)/(va*vc))/up=(wc*ua/(va*vc))*wr := by
  constructor <;> apply Units.ext <;> push_cast <;> field_simp

/-- Charging each three-triangle comparison to its escaping positions. -/
theorem escape_charge {a g bad n outside : ℕ} (cover : a ≤ g+bad)
    (multiplicity : bad ≤ 3*n*outside) : a ≤ g+3*n*outside := by omega

/-- A line-cap bound on the occupancy of every translate of a progression side. -/
theorem progression_side {d l k h : ℝ} (hd : 0 < d)
    (count : d*l ≤ k*(h*d)) : l ≤ k*h := by
  apply (le_of_mul_le_mul_right (a := d) (by simpa [mul_comm,mul_assoc,mul_left_comm] using count) hd)

end OrderedGridsGains
