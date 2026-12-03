import Mathlib

namespace NeighboringPivots

/-- A quadratic restricted to one anchor axis is fixed by its two roots and
its value at the crossing of the axes. -/
theorem axis_factor {A B k a b : ℝ} (hab : a ≠ b)
    (ha : A*a^2+B*a+k=0) (hb : A*b^2+B*b+k=0) :
    B = -A*(a+b) ∧ k=A*a*b := by
  have h : (a-b)*(A*(a+b)+B)=0 := by linear_combination ha-hb
  have e := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
  constructor
  · linarith
  · linear_combination ha - a*e

/-- A clean extra spoke forces both remaining coefficients of a cubic whose
value at the anchor crossing is zero to vanish. -/
theorem mixed_patch_kernel {x y s α β h l : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : s ≠ 0) (hd : x ≠ y) (ha : α ≠ 0)
    (first : x*s*(h+l*(α*x+β*s))=0) (second : y*s*(h+l*(α*y+β*s))=0) :
    h=0 ∧ l=0 := by
  have f := (mul_eq_zero.mp first).resolve_left (mul_ne_zero hx hs)
  have g := (mul_eq_zero.mp second).resolve_left (mul_ne_zero hy hs)
  have e : l*(α*(x-y))=0 := by linear_combination f-g
  have hl := (mul_eq_zero.mp e).resolve_right (mul_ne_zero ha (sub_ne_zero.mpr hd))
  exact ⟨by simpa [hl] using f,hl⟩

/-- A marked point outside the axes validates a normalized cubic precisely
when its lifted coordinates lie on the corresponding line. -/
theorem lifted_validation {x y P Q t h l : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    P+Q-1+x*y*(h+l*t)=0 ↔ (1-P-Q)/(x*y)=h+l*t := by
  rw [div_eq_iff (mul_ne_zero hx hy)]
  constructor <;> intro e <;> linear_combination -e

/-- Two points with distinct first coordinates give a unique pair of line coefficients. -/
theorem unique_lifted_line {s t h l H L : ℝ} (d : s ≠ t)
    (first : h+l*s=H+L*s) (second : h+l*t=H+L*t) : h=H ∧ l=L := by
  have e : (l-L)*(s-t)=0 := by linear_combination first-second
  have hl := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr d))
  exact ⟨by linarith [show l*s=L*s by rw [hl]],hl⟩

/-- Bound certified pivot pairs from the sizes of their cubic lists. -/
theorem list_growth {ι : Type*} (s : Finset ι) (count : ι → ℕ) (m e : ℕ)
    (hm : ∀ i ∈ s, count i ≤ m)
    (edges : 2*e ≤ ∑ i ∈ s, count i*(count i-1)) :
    2*e ≤ (∑ i ∈ s, count i)*(m-1) := by
  apply edges.trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hm i hi) 1)

def leftMap (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x-1,1;0,1]
def otherMap (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x,0;x,1-x]
def numerator (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := (x-1)^2
  !![-x-d,x^2+d;-1-d,x+d]

/-- Multiplying by BA clears the inverses in the commutator. -/
theorem commutator_product (x : ℝ) :
    numerator x * (otherMap x * leftMap x) = (x-1)^2 • (leftMap x * otherMap x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMap, otherMap, numerator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- After dividing the numerator by (x-1)^2 its square is minus the identity. -/
theorem commutator_square (x : ℝ) :
    numerator x * numerator x = -((x-1)^4) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- With U at infinity and V at zero the commutator sees only the
separation of the two left marks. -/
theorem gap_product (a b : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,a*(a-b);1,-b]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,b*(b-a);1,-a]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0,-(a-b)^2;1,0]
    J * (B*A) = (a-b) • (A*B) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A left pair with unit separation realizes every admissible cross-ratio. -/
theorem fixed_gap_range {x : ℝ} (hx : 1 < x) :
    ∃ a b : ℝ, 0<a ∧ a<b ∧ b-a=1 ∧ b/a=x := by
  have h : 0<x-1 := by linarith
  refine ⟨1/(x-1), 1/(x-1)+1, by positivity, by linarith, by ring, ?_⟩
  field_simp [ne_of_gt h]
  ring

/-- Both unmarked images are strictly between the right-hand marks in their chart. -/
theorem interior_images {x : ℝ} (hx : 1 < x) :
    let d := (x-1)^2
    1 < (x+d)/(1+d) ∧ (x+d)/(1+d) < (x^2+d)/(x+d) ∧ (x^2+d)/(x+d) < x := by
  dsimp
  have a : 0 < (x-1)^2 := sq_pos_of_pos (by linarith)
  have b : 0 < 1+(x-1)^2 := by linarith
  have c : 0 < x+(x-1)^2 := by linarith
  have quart : 0 < (x-1)^4 := pow_pos (by linarith) 4
  have cube : 0 < (x-1)^3 := pow_pos (by linarith) 3
  refine ⟨(lt_div_iff₀ b).2 (by linarith), (div_lt_div_iff₀ b c).2 ?_,
    (div_lt_iff₀ c).2 ?_⟩ <;> nlinarith

/-- In the affine chart complementary to the carrier, squaring the plane
commutator gives a point reflection. -/
theorem affine_square {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (b x : V) (sq : ∀ y, J (J y) = -y) :
    J (J x+b)+b= -x+(J b+b) := by rw [map_add, sq, add_assoc]

/-- The affine commutator fixes exactly the center of that reflection. -/
theorem affine_fixed {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (b x : V) (sq : ∀ y, J (J y) = -y) :
    J x+b=x ↔ x=(1/2:ℝ) • (J b+b) := by
  constructor
  · intro fixed
    have h := affine_square J b x sq
    rw [fixed, fixed] at h
    have e : (2:ℝ) • x = J b+b := by
      rw [two_smul]
      calc x+x = x+(-x+(J b+b)) := congrArg (x+·) h
           _ = J b+b := by abel
    rw [← e, smul_smul]; norm_num
  · rintro rfl
    rw [map_smul, map_add, sq]
    module

end NeighboringPivots
