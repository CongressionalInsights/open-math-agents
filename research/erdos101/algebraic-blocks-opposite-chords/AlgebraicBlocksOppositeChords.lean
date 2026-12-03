import Mathlib

/-! Supporting identities for crossed points of paired blocks and for opposite marked chords. -/
namespace AlgebraicBlocksOppositeChords

/-- One coordinate of the crossed point, linear in the products for each paired block. -/
theorem segre_coordinate (a b c A B C x y z X Y Z : ℝ) :
    (C*x-A*z)*(a*Y-b*X) - (A*y-B*x)*(c*X-a*Z) =
    (B*c-C*b)*(x*X) + C*a*(x*Y) - B*a*(x*Z) -
    A*c*(y*X) + A*a*(y*Z) + A*b*(z*X) - A*a*(z*Y) := by ring

/-- The fixed-link estimate with a quantified fraction of original paired mates. -/
theorem mate_fraction {n m k alpha e J N loss tail : ℝ}
    (hn : 0 < n) (hJ : 0 ≤ J) (planes : 2*N ≤ (k-2)*n)
    (hits : alpha*m*n ≤ e) (bound : e ≤ loss+4*J*N+tail)
    (small₁ : loss ≤ alpha*m*n/4) (small₂ : tail ≤ alpha*m*n/4) :
    alpha*m ≤ 4*(k-2)*J := by
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr planes) hJ]

def secant (x y u v : ℝ) := (u-x)*(v-x)*(u+v+x)-(x^3-y)

theorem cusp_secant_value (x y u v : ℝ) :
    secant x y u v = y-((u^2+u*v+v^2)*x-u*v*(u+v)) := by unfold secant; ring

def displacement (x y d e u v : ℝ) := secant x y (u+d) v - secant x y u (v+e)

/-- These two finite differences also prove the displacement polynomial is nonzero. -/
theorem translation_quadratic (x y d e u v : ℝ) :
    displacement x y d e (u+1) v + displacement x y d e (u-1) v -
      2*displacement x y d e u v = -2*e ∧
    displacement x y d e u (v+1) + displacement x y d e u (v-1) -
      2*displacement x y d e u v = 2*d := by
  unfold displacement secant; constructor <;> ring

theorem cusp_shift_agreement {w a t d e : ℝ}
    (first : a+d+t+w=0) (second : a+t+e+w=0) : d=e := by linarith

/-- The chord law on any irreducible cubic identifies the two endpoint shifts. -/
theorem chord_group_shift {G : Type*} [AddCommGroup G] {a ap z zp b h : G}
    (first : ap+z+b=h) (second : a+zp+b=h) : ap-a=zp-z := by
  have sums : ap+z=a+zp := add_right_cancel (first.trans second.symm)
  calc
    ap-a = (ap+z)-(a+z) := by abel
    _ = (a+zp)-(a+z) := by rw [sums]
    _ = zp-z := by abel

/-- All chords from a fixed completion and one shift share this residual point. -/
theorem residual_group_point {G : Type*} [AddCommGroup G] {a ap z b h step : G}
    (shift : ap-a=step) (record : ap+z+b=h) : a+z+(b+step)=h := by
  rw [← shift, ← record]
  abel

/-- Eliminating the quadratic term at the concrete off-cusp point (-1,-2). -/
theorem six_linear_remainder (a t : ℝ) :
    (a+2)*secant (-1) (-2) a (t+2) - (a+1)*secant (-1) (-2) (a+1) t =
    (3*a^2+9*a+6)*t + (2*a^3+9*a^2+13*a+5) := by unfold secant; ring

noncomputable def fourthFraction (i j k l : ℝ) := (l-i)*(j-k)/((l-k)*(j-i))

/-- Exchanging the two ordered sides of a reciprocal pairing preserves this fraction. -/
theorem reciprocal_fraction (i j k l : ℝ) :
    fourthFraction i j k l = fourthFraction k l i j := by
  unfold fourthFraction
  rw [mul_comm (j-k) (l-i), mul_comm (j-i) (l-k)]

theorem template_fraction : fourthFraction 0 1 2 3 = -3 := by norm_num [fourthFraction]

/-- The intersection of the original and opposite lines is also valid at infinity. -/
theorem opposite_intersection (a b v u : ℝ) :
    let d := v-a
    let g := u-b
    let X := d
    let Z := d-g
    let Y := (Z-X)*a+X*b
    (Z-X)*v+X*u=Y := by dsimp; ring

/-- Evaluate the secant through the two unused role marks at that same intersection. -/
theorem fourth_secant (a b v u l m : ℝ) :
    let d := v-a
    let g := u-b
    let X := d
    let Z := d-g
    (Z-X)*(a+l*d)+X*(b+(1-m)*g)-((Z-X)*a+X*b) = d*g*(1-l-m) := by dsimp; ring

theorem fourth_concurrence {d g l m : ℝ} (hd : d≠0) (hg : g≠0) :
    d*g*(1-l-m)=0 ↔ l+m=1 := by
  rw [mul_eq_zero, or_iff_right (mul_ne_zero hd hg)]
  constructor <;> intro h <;> linarith

theorem negative_fractions_miss {d g l m : ℝ} (hd : d≠0) (hg : g≠0)
    (hl : l<0) (hm : m<0) : d*g*(1-l-m)≠0 := by
  intro h
  have := (fourth_concurrence hd hg).mp h
  linarith

/-- A menu on a marked mate pair covers at most k times the multiplicity per site. -/
theorem chord_list_bound {P F : Type*} [DecidableEq F]
    (sites : Finset P) (edges : Finset F) (atSite : P → Finset F) (k r n : ℕ)
    (listed : edges ⊆ sites.biUnion atSite) (size : sites.card ≤ k)
    (multiplicity : ∀ p ∈ sites, (atSite p).card ≤ r*n) :
    edges.card ≤ k*(r*n) := by
  exact (Finset.card_le_card listed).trans <|
    (Finset.card_biUnion_le_card_mul sites atSite (r*n) multiplicity).trans
      (Nat.mul_le_mul_right _ size)

/-- Independent choices of an original and an opposite neighbor at one partner. -/
theorem two_neighbor_sets {A B : Type*} (original : Finset A) (opposite : Finset B)
    (d : ℕ) (h₁ : d ≤ original.card) (h₂ : d ≤ opposite.card) :
    d^2 ≤ (original ×ˢ opposite).card := by
  rw [pow_two, Finset.card_product]
  exact Nat.mul_le_mul h₁ h₂

end AlgebraicBlocksOppositeChords
