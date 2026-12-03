import Mathlib

/-! Supporting algebra for the observed ray planes and finite estimates for partner selection. -/
namespace MarkedRayPlanesPartnerGrowth

def incidence (u t w c v h : ℝ) :=
  (-t*w-u*(1-u))*c + u*t*w*v + t*w*h + (1-u)*(t+u)*(w+u)

/-- Restrict the pencil's ray equation to two points on a common observed line. -/
theorem ray_plane (u t w c v h : ℝ) :
    w*(c*(1-t-u)+v*t*u+h*t) - (w+u)*(c-t-u)*(1-u) =
    incidence u t w c v h := by unfold incidence; ring

theorem unordered_pair (u t w c v h : ℝ) :
    incidence u t w c v h = incidence u w t c v h := by unfold incidence; ring

/-- After normalizing the coefficient of h, the c coefficient determines the product. -/
theorem recover_product {u alpha p q : ℝ} (hu : u*(1-u) ≠ 0)
    (hp : (alpha+1)*p = -(u*(1-u))) (hq : (alpha+1)*q = -(u*(1-u))) : p = q := by
  have ha : alpha+1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hp
    exact hu (neg_eq_zero.mp hp.symm)
  exact mul_left_cancel₀ ha (hp.trans hq.symm)

/-- The constant term then gives the sum. -/
theorem recover_sum {u p t s v : ℝ} (hu : (1-u)*u ≠ 0)
    (h₁ : v*p = (1-u)*(p+u*t+u^2)) (h₂ : v*p = (1-u)*(p+u*s+u^2)) :
    t = s := by
  apply mul_left_cancel₀ hu
  linear_combination h₂ - h₁

theorem recover_unordered {t w x y : ℝ} (hs : t+w=x+y) (hp : t*w=x*y) :
    (t=x ∧ w=y) ∨ (t=y ∧ w=x) := by
  have h : (t-x)*(t-y)=0 := by linear_combination t*hs - hp
  rcases mul_eq_zero.mp h with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

def lineRelation (p q r s a c : ℝ) :=
  (c-1)*a^2 - (p*c^2+(q+r)*c+s)*a + c*(p*c+q)

theorem anchor_line {p q r s a b c : ℝ} (hv : a*b=p*c+q)
    (hh : -a*b*c+a*c-a+b*c=r*c+s) : lineRelation p q r s a c=0 := by
  unfold lineRelation
  linear_combination a*hh + (a*c-c)*hv

def mateCubic (p q r s x y z : ℝ) :=
  x*z*(z-x) - (p*z^2+(q+r)*x*z+s*x^2)*y + (p*z+q*x)*y^2

theorem mate_pullback (p q r s x y z : ℝ) (hx : x≠0) (hy : y≠0) :
    x^2*y^2*lineRelation p q r s (z/y) (z/x) = z*mateCubic p q r s x y z := by
  unfold lineRelation mateCubic
  field_simp
  <;> ring

theorem mate_cubic_nonzero (p q r s : ℝ) : mateCubic p q r s 1 0 2 = 2 := by
  unfold mateCubic; ring

theorem cusp_chord (a b c : ℝ) :
    a*(b^3-c^3)+b*(c^3-a^3)+c*(a^3-b^3) =
      (b-a)*(c-a)*(c-b)*(a+b+c) := by ring

/-- Dilation of a coordinate on a connector preserves its ordered cross-ratio. -/
theorem connector_ratio (scale u v : ℝ) (hs : scale ≠ 0) (hv : v ≠ 0) :
    (scale*u)/(scale*v) = u/v := by field_simp

theorem sparse_array_size (r s : ℕ) :
    4*(r+s)+24*r*s = 2*(r+s+12*r*s)+2*(r+s) := by ring

/-- Each previously chosen line forbids at most b further choices. -/
theorem remaining_choices {V : Type*} [DecidableEq V]
    (pool chosen : Finset V) (forbidden : V → Finset V) (b : ℕ)
    (cap : ∀ p ∈ chosen, (forbidden p).card ≤ b) :
    pool.card - chosen.card*b ≤ (pool \ chosen.biUnion forbidden).card := by
  have h := Finset.card_biUnion_le_card_mul chosen forbidden b cap
  exact (Nat.sub_le_sub_left h _).trans (Finset.le_card_sdiff _ _)

/-- A maximal selection covers its pool by the conflicts of its members. -/
theorem maximal_selection {V : Type*} [DecidableEq V]
    (pool chosen : Finset V) (conflict : V → Finset V) (b : ℕ)
    (covered : pool ⊆ chosen.biUnion conflict)
    (cap : ∀ p ∈ chosen, (conflict p).card ≤ b) : pool.card ≤ chosen.card*b :=
  (Finset.card_le_card covered).trans (Finset.card_biUnion_le_card_mul chosen conflict b cap)

end MarkedRayPlanesPartnerGrowth
