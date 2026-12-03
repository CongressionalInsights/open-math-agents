import Mathlib

namespace OverlapAndCycles

/-- Two different lifted lines that share two observations can do so only
at a common first coordinate. -/
theorem overlap_direction {h l H L s t : ℝ} (different : h ≠ H ∨ l ≠ L)
    (first : h+l*s=H+L*s) (second : h+l*t=H+L*t) : s=t := by
  have prod : (l-L)*(s-t)=0 := by linear_combination first-second
  rcases mul_eq_zero.mp prod with e | e
  · have eq := sub_eq_zero.mp e
    have hh : h=H := by simpa [eq] using first
    rcases different with d | d
    · exact (d hh).elim
    · exact (d eq).elim
  · exact sub_eq_zero.mp e

/-- An exceptional direction can really be a common line component. -/
theorem exceptional_factor (x y k : ℝ) :
    25-x^2-y^2+x*y*(2+k*(x-y-5))=(x-y-5)*(-(x-y+5)+k*x*y) := by ring

/-- Charge rooted tree samples to the unordered mark pairs they use. -/
theorem pair_charge {ι : Type*} (pairs : Finset ι) (uses : ι → ℕ) (C : ℕ)
    (bound : ∀ a ∈ pairs, uses a ≤ C) : (∑ a ∈ pairs, uses a) ≤ pairs.card*C := by
  simpa using (Finset.sum_le_sum bound : (∑ a ∈ pairs, uses a) ≤ ∑ _a ∈ pairs, C)

/-- Counting the pairs of incidences involving removed high-degree vertices. -/
theorem trim_high_degrees {ι : Type*} (vertices : Finset ι) (degree : ι → ℕ)
    (cutoff edges : ℕ) (rich : ∀ x ∈ vertices, cutoff ≤ degree x)
    (budget : (∑ x ∈ vertices, degree x) ≤ 2*edges) : vertices.card*cutoff ≤ 2*edges := by
  apply le_trans _ budget
  simpa using (Finset.sum_le_sum rich : (∑ _x ∈ vertices, cutoff) ≤ ∑ x ∈ vertices, degree x)

/-- The exponent left after charging squared populations in rich cubic classes. -/
theorem cubic_threshold {κ ε : ℝ} (loss : ε < 37*κ/2) :
    9+ε-(37/2:ℝ)*(14/37+κ)<2 := by linarith

/-- In the two vertex-normalized lifts the transverse coefficients add to -1. -/
theorem transverse_sum {r v : ℝ} (different : r ≠ v) :
    v/(r-v)+r/(v-r) = -1 := by
  field_simp [sub_ne_zero.mpr different, sub_ne_zero.mpr different.symm]
  ring

/-- Ratio of the two vector lifts of the first transfer of a shared edge. -/
theorem first_transfer {r v : ℝ} (hr : r ≠ 0) (different : r ≠ v) :
    (v/(r-v)/r)/(r/(v-r)) = -v/r^2 := by
  field_simp [hr, sub_ne_zero.mpr different, sub_ne_zero.mpr different.symm]
  ring

/-- At the first right mark the lifted second transfers are opposite vectors. -/
theorem second_transfer {r v : ℝ} (different : r ≠ v) :
    1+v/(r-v) = -(r/(v-r)) ∧ r*(1+r/(v-r)) = r/(v-r)*v := by
  constructor <;> field_simp [sub_ne_zero.mpr different, sub_ne_zero.mpr different.symm] <;> ring

/-- The four edge ratios multiply independently of the four vertex gauges. -/
theorem cycle_gauge {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (f g h k : ℝ) : (b/a*f)*(c/b*g)*(d/c*h)*(a/d*k)=f*g*h*k := by
  field_simp

/-- A unit product on the rectangle at one reference edge gives consistent
vertex scales on its opposite edge. -/
theorem synchronize_edge {root row col edge : ℝ} (hr : row ≠ 0) (hc : col ≠ 0)
    (rectangle : root*edge=row*col) : ((root/col)/row)*edge=1 := by
  field_simp [hr,hc]
  linear_combination rectangle

/-- Four vector representatives in cyclic order. Each pivot fixes its own
representative and has equal coefficients on both opposite-bank vertices. -/
def firstA (b x u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,x,u,x; 0,b,0,0; 0,0,b,0; 0,0,0,b]
def firstB (c y v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c,0,0,0; y,1,y,v; 0,0,c,0; 0,0,0,c]
def secondA (b x w : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![b,0,0,0; 0,b,0,0; w,x,1,x; 0,0,0,b]
def secondB (c y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c,0,0,0; 0,c,0,0; 0,0,c,0; y,z,y,1]

/-- The closed square and its reversed word have equal traces, even with
four independently chosen same-bank coefficients. -/
theorem flat_square_trace (b c x y u v w z : ℝ) :
    (firstA b x u * firstB c y v * secondA b x w * secondB c y z).trace =
    (secondB c y z * secondA b x w * firstB c y v * firstA b x u).trace := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    firstA, firstB, secondA, secondB] <;> ring

end OverlapAndCycles
