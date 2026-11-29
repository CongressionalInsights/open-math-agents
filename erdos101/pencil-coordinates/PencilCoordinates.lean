import Mathlib

/-! In the projective frame P,Q at horizontal/vertical infinity and
U=(0,0), V=(1,1), the second pair of pencil parameters are S,T. -/
namespace FourPencilCoordinates

noncomputable def S (x y : ℝ) := x/(y-x)
noncomputable def T (x y : ℝ) := (x-1)/(y-x)

theorem inverse {x y : ℝ} (h : y ≠ x) :
    S x y - T x y ≠ 0 ∧ S x y / (S x y - T x y) = x ∧
      (S x y + 1) / (S x y - T x y) = y := by
  have hd := sub_ne_zero.mpr h
  have he : S x y - T x y = 1/(y-x) := by unfold S T; field_simp; ring
  rw [he]
  refine ⟨div_ne_zero one_ne_zero hd,?_,?_⟩
  · unfold S; field_simp
  · unfold S; field_simp; ring

theorem pencil_fibers {x y s t : ℝ} (h : y ≠ x) :
    (S x y = s ↔ x = s*(y-x)) ∧ (T x y = t ↔ x-1 = t*(y-x)) := by
  exact ⟨div_eq_iff (sub_ne_zero.mpr h),div_eq_iff (sub_ne_zero.mpr h)⟩

/-- The same carrier is an affine graph in each pencil chart. -/
theorem carrier_iff {x y m b : ℝ} (h : y ≠ x) (hb : b ≠ 0) :
    y = m*x+b ↔ T x y = (m+b-1)/b*S x y-1/b := by
  unfold T S
  constructor <;> intro he
  · field_simp
    nlinarith [he]
  · field_simp [sub_ne_zero.mpr h] at he
    nlinarith

/-- Recover the original affine line from its affine graph in S,T. -/
theorem dual_inverse {m b : ℝ} (hb : b ≠ 0) :
    let M := (m+b-1)/b
    let B := -1/b
    1+(1-M)/B = m ∧ -1/B = b := by
  dsimp; constructor <;> field_simp
  ring

/-- Cleared equation for the exact ordered ratio in #68260, using two
horizontal coordinates and two S-coordinates. Distinct marks on the
carrier give nonzero cross-ratio denominator in either description. -/
theorem mixed_ratio {a b c d h k r : ℝ} (hk : k ≠ 0)
    (hc : h*c+k ≠ 0) (hd : h*d+k ≠ 0) :
    let s := c/(h*c+k)
    let t := d/(h*d+k)
    (d-c)*(b-a) = r*((d-a)*(b-c)) ↔
      k*(t-s)*(b-a) = r*(((k+h*a)*t-a)*(b-(k+h*b)*s)) := by
  dsimp
  let sc := c/(h*c+k)
  let sd := d/(h*d+k)
  have hsc : sc*(h*c+k) = c := div_mul_cancel₀ _ hc
  have hsd : sd*(h*d+k) = d := div_mul_cancel₀ _ hd
  have h₁ : (sd-sc)*((h*d+k)*(h*c+k)) = k*(d-c) := by
    linear_combination (h*c+k)*hsd - (h*d+k)*hsc
  have h₂ : ((k+h*a)*sd-a)*(h*d+k) = k*(d-a) := by linear_combination (k+h*a)*hsd
  have h₃ : (b-(k+h*b)*sc)*(h*c+k) = k*(b-c) := by linear_combination -(k+h*b)*hsc
  change _ ↔ k*(sd-sc)*(b-a) = r*(((k+h*a)*sd-a)*(b-(k+h*b)*sc))
  conv_rhs => rw [← mul_left_inj' (mul_ne_zero hd hc)]
  calc
    _ ↔ k^2*((d-c)*(b-a)) = k^2*(r*((d-a)*(b-c))) :=
      (mul_right_inj' (pow_ne_zero 2 hk)).symm
    _ ↔ _ := by
      conv_lhs => rw [show k^2*((d-c)*(b-a)) = k*(k*(d-c))*(b-a) by ring, ← h₁,
        show k^2*(r*((d-a)*(b-c))) = r*((k*(d-a))*(k*(b-c))) by ring, ← h₂, ← h₃]
      constructor <;> intro he <;> linear_combination he

end FourPencilCoordinates

namespace CubeShell

/-- The squared norm of an interpolant of two points on one sphere
remembers their squared distance, at every tag other than 0 and 1. -/
theorem shell_identity {ι : Type*} [Fintype ι] (p q : ι → ℝ) (t R : ℝ)
    (hp : ∑ i, (p i)^2 = R) (hq : ∑ i, (q i)^2 = R) :
    ∑ i, ((1-t)*p i+t*q i)^2 =
      R-t*(1-t)*∑ i, (p i-q i)^2 := by
  calc
    _ = ∑ i, ((1-t)*(p i)^2+t*(q i)^2-t*(1-t)*(p i-q i)^2) := by
      apply Finset.sum_congr rfl
      intro i hi; ring
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
                    ← Finset.mul_sum,← Finset.mul_sum,hp,hq]; ring

theorem recover_distance {ι : Type*} [Fintype ι] (p q : ι → ℝ) {t R J : ℝ}
    (ht : t ≠ 0) (ht' : t ≠ 1)
    (hp : ∑ i, (p i)^2 = R) (hq : ∑ i, (q i)^2 = R)
    (hs : ∑ i, ((1-t)*p i+t*q i)^2 = R-t*(1-t)*J) :
    ∑ i, (p i-q i)^2 = J := by
  rw [shell_identity p q t R hp hq] at hs
  exact mul_left_cancel₀ (mul_ne_zero ht (sub_ne_zero.mpr ht'.symm)) (sub_right_inj.mp hs)

/-- Pairwise inequivalent four-slot coordinate alphabets admit no
four-point line varying in two coordinates: either order of affine
identification forces the two alphabet parameters to be equal. -/
theorem alphabets {a b t u : ℝ}
    (h : (b=0 ∧ a+b=1 ∧ a*t+b=u) ∨
         (b=u+1 ∧ a+b=u ∧ a*t+b=1)) : t = u := by
  rcases h with ⟨rfl,ha,ht⟩ | ⟨rfl,ha,ht⟩
  · simp_all
  · have ha' : a = -1 := by linarith
    rw [ha'] at ht
    linarith

private def InAlphabet (u x : ℝ) : Prop := x=0 ∨ x=1 ∨ x=u ∨ x=u+1

private theorem sorted_alphabet {u a b c d : ℝ} (hu : 2 ≤ u)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : InAlphabet u a) (hb : InAlphabet u b) (hc : InAlphabet u c) (hd : InAlphabet u d) :
    a=0 ∧ b=1 ∧ c=u ∧ d=u+1 := by
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;> try linarith
  all_goals rcases hc with hc|hc|hc|hc <;> try linarith
  all_goals rcases hd with hd|hd|hd|hd <;> first | exact ⟨ha,hb,hc,hd⟩ | linarith

theorem affine_alphabet_rigidity {a b t u : ℝ} (ha : a ≠ 0) (ht : 2 ≤ t) (hu : 2 ≤ u)
    (map : ∀ x, x ∈ ({0,1,t,t+1} : Finset ℝ) →
      a*x+b ∈ ({0,1,u,u+1} : Finset ℝ)) : t = u := by
  have each (x : ℝ) (hx : x ∈ ({0,1,t,t+1} : Finset ℝ)) : InAlphabet u (a*x+b) := by
    simpa [InAlphabet] using map x hx
  have h₀ := each 0 (by simp)
  have h₁ := each 1 (by simp)
  have h₂ := each t (by simp)
  have h₃ := each (t+1) (by simp)
  rcases lt_or_gt_of_ne ha with hn | hp
  · have ord := sorted_alphabet hu (a := a*(t+1)+b) (b := a*t+b) (c := a*1+b) (d := a*0+b)
      (by linarith) (by nlinarith [mul_neg_of_neg_of_pos hn (show 0 < t-1 by linarith)])
      (by linarith) h₃ h₂ h₁ h₀
    apply alphabets (a := a) (b := b)
    exact Or.inr ⟨by simpa using ord.2.2.2,by simpa using ord.2.2.1,ord.2.1⟩
  · have ord := sorted_alphabet hu (a := a*0+b) (b := a*1+b) (c := a*t+b) (d := a*(t+1)+b)
      (by linarith) (by nlinarith [mul_pos hp (show 0 < t-1 by linarith)])
      (by linarith) h₀ h₁ h₂ h₃
    exact alphabets (a := a) (b := b) (Or.inl ⟨by simpa using ord.1,by simpa using ord.2.1,ord.2.2.1⟩)

noncomputable def ratio (t : ℝ) := -1/(t^2-1)

theorem ratio_value (t : ℝ) (ht : 2 ≤ t) :
    (t+1-t)*(1-0) = ratio t*((t+1-0)*(1-t)) ∧ -1 < ratio t ∧ ratio t < 0 := by
  have h : 1 < t^2-1 := by nlinarith [sq_nonneg (t-2)]
  unfold ratio
  refine ⟨?_,(lt_div_iff₀ (by linarith)).mpr (by linarith),
    div_neg_of_neg_of_pos (by norm_num) (by linarith)⟩
  field_simp; ring

theorem ratio_injective {t u : ℝ} (ht : 2 ≤ t) (hu : 2 ≤ u)
    (h : ratio t = ratio u) : t = u := by
  unfold ratio at h
  have ht' : 0 < t^2-1 := by nlinarith [sq_nonneg (t-2)]
  have hu' : 0 < u^2-1 := by nlinarith [sq_nonneg (u-2)]
  field_simp at h
  nlinarith [sq_nonneg (t-u)]

/-- The six ordered projective values of a nonharmonic orbit have only
one representative between -1 and 0. -/
theorem negative_orbit_unique {r s : ℝ} (hr : -1 < r) (hr' : r < 0) (hs : -1 < s) (hs' : s < 0)
    (orb : s=r ∨ s=1/r ∨ s=1-r ∨ s=1/(1-r) ∨ s=r/(r-1) ∨ s=(r-1)/r) : s=r := by
  rcases orb with h|h|h|h|h|h
  · exact h
  · subst s; have := (lt_div_iff_of_neg hr').mp hs; linarith
  · linarith
  · subst s; linarith [div_pos (show (0:ℝ)<1 by norm_num) (show 0<1-r by linarith)]
  · subst s; linarith [div_pos_of_neg_of_neg hr' (show r-1<0 by linarith)]
  · subst s; linarith [div_pos_of_neg_of_neg (show r-1<0 by linarith) hr']

end CubeShell

#print axioms FourPencilCoordinates.carrier_iff
#print axioms FourPencilCoordinates.mixed_ratio
#print axioms CubeShell.recover_distance
#print axioms CubeShell.ratio_injective

#print axioms CubeShell.affine_alphabet_rigidity
#print axioms CubeShell.negative_orbit_unique
