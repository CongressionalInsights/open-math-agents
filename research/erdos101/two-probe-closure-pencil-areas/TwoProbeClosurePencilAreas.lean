import Mathlib

/-! Local identities for two horizontal probes and four directions in a shared pencil. -/
namespace TwoProbeClosurePencilAreas

/-- The product of the two fitted denominators clears a quartic on both measured heights. -/
theorem two_probe_eliminant {y z A B D E : ℝ}
    (h₀ : A = D*(y*z)) (h₁ : B = E*((1-y)*(1-z))) (T : ℝ) :
    D*E*T^2-(D*E+A*E-B*D)*T+A*E = D*E*((T-y)*(T-z)) := by
  rw [h₀,h₁]
  ring

/-- Two cancelled probes at a root of the leading coefficient force a vertical component. -/
theorem two_cancellations {s a t u : ℝ} (htu : t ≠ u)
    (ht : -s*t+a=0) (hu : -s*u+a=0) : s=0 ∧ a=0 := by
  have hh : s*(t-u)=0 := by linear_combination hu-ht
  have hs := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr htu)
  exact ⟨hs,by simpa [hs] using ht⟩

/-- A three-ray minimum rank leaves at least three removable indices in common. -/
theorem common_removable {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (hs : 4 ≤ s.card) (ht : 4 ≤ t.card) (hu : (s ∪ t).card ≤ 5) :
    3 ≤ (s ∩ t).card := by
  have h := Finset.card_union_add_card_inter s t
  omega

/-- Reflected heights agree at their reflection axis and otherwise differ by a vertical sum. -/
theorem reflected_product (c y z t : ℝ) :
    (t-(2*c-y))*(t-(2*c-z))-(t-y)*(t-z) = (2*c-2*t)*(2*c-y-z) := by ring

/-- Under order-two matching on a nodal cubic the four mixed incidences also give a rectangle. -/
theorem nodal_rectangle {p z b : ℝ} (h : (-p)*z*b=1) :
    p*(-z)*b=1 ∧ p*z*(-b)=1 ∧ (-p)*(-z)*(-b)=1 := by
  constructor
  · linear_combination h
  constructor <;> linear_combination h

/-- The intersection on the base gives the cross-ratio of heights in the pencil through v. -/
theorem pencil_transfer (s t : ℝ) :
    s*(1-t)/(s*(1-t)-(s-t)) = (s*(t-1))/((s-1)*t) := by
  rw [show s*(1-t)-(s-t) = -(s-1)*t by ring]
  rw [neg_mul,div_neg,neg_div']
  congr 1
  ring

/-- The three opposite bracket products of four pencil directions obey the real Plücker relation. -/
theorem pencil_bracket_products (i e l k : ℝ) :
    (i-l)*(e-k)-(i-k)*(e-l)=(i-e)*(l-k) := by ring

/-- The three products grow by the same factor under separate changes of lifts. -/
theorem opposite_rescaling (c x y z w : ℝ) :
    (c*x*z)*(c*y*w) = (c*x*w)*(c*y*z) ∧
    (c*x*w)*(c*y*z) = (c*x*y)*(c*z*w) := by constructor <;> ring

/-- With the largest product made one, one of the smaller products is in the half-open half interval. -/
theorem larger_half {a b : ℝ} (ha : 0<a) (hb : 0<b) (hs : a+b=1) :
    (1/2 ≤ a ∧ a<1) ∨ (1/2 ≤ b ∧ b<1) := by
  rcases le_total a b with h | h
  · exact Or.inr ⟨by linarith,by linarith⟩
  · exact Or.inl ⟨by linarith,by linarith⟩

/-- Multiplicative separation of at least two rules out a second candidate in that interval. -/
theorem dyadic_separation {a b : ℝ} (ha : 1/2 ≤ a) (hb : b<1) : ¬ 2*a ≤ b := by linarith

/-- Rational relative changes of both ratios fix a reading outside the rationals. -/
theorem irrational_reference {s t : ℝ} (hs : ∀ z : ℚ, s ≠ (z:ℝ))
    (x y : ℚ) (hx : t=s*(x:ℝ)) (hy : 1-t=(1-s)*(y:ℝ)) : t=s := by
  have hid : s*((x:ℝ)-(y:ℝ))=1-(y:ℝ) := by linear_combination -hx-hy
  by_cases hxy : x=y
  · rw [hxy] at hid hx
    have h1 : (y:ℝ)=1 := by simp only [sub_self,mul_zero] at hid; linarith
    simpa [h1] using hx
  · exfalso
    apply hs ((1-y)/(x-y))
    push_cast
    apply (eq_div_iff (by exact_mod_cast sub_ne_zero.mpr hxy)).mpr
    exact hid

open Polynomial

/-- Two fits on a cubic agree after clearing denominators everywhere once they agree on five fibres. -/
theorem extend_probe_fit (P D A E : Polynomial ℝ) (rays : Finset ℝ)
    (hP : P.natDegree ≤ 3) (hD : D.natDegree ≤ 1) (hA : A.natDegree ≤ 2)
    (hE : E.natDegree ≤ 1) (many : 5 ≤ rays.card)
    (h : ∀ x ∈ rays, E.eval x * P.eval x = D.eval x * A.eval x) : E*P = D*A := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ rays
  · simpa only [eval_mul] using h
  · have h₁ : (E*P).natDegree ≤ 4 := natDegree_mul_le_of_le hE hP
    have h₂ : (D*A).natDegree ≤ 3 := natDegree_mul_le_of_le hD hA
    omega

/-- A cubic numerator would make the fitted denominator a nonzero constant. -/
theorem cubic_numerator {P D A E : Polynomial ℝ} (hP : P.natDegree=3)
    (hD : D.natDegree ≤ 1) (hA : A.natDegree ≤ 2) (hE : E ≠ 0) (same : E*P=D*A) :
    E.natDegree=0 := by
  have hp : P ≠ 0 := by intro hz; simp [hz] at hP
  have hh : (D*A).natDegree ≤ 3 := natDegree_mul_le_of_le hD hA
  rw [← same,natDegree_mul hE hp,hP] at hh
  omega

/-- The same identity holds for homogeneous ray representatives, including a ray at infinity. -/
theorem homogeneous_plucker (i e l k : ℝ × ℝ) (br : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (h : ∀ p q, br p q = p.1*q.2-p.2*q.1) :
    br i l*br e k-br i k*br e l=br i e*br l k := by simp only [h]; ring

/-- Each signed area is handled through the coset of its absolute value. -/
def Dyadic (a c : ℝ) : Prop := ∃ k : ℤ, a=c*(2:ℝ)^k

theorem quotient_dyadic {a b c d : ℝ} (ha : Dyadic a c) (hb : Dyadic b d) :
    Dyadic (a/b) (c/d) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m-n,by rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]; ring⟩

/-- A single dyadic coset meets the half-open interval in at most one value. -/
theorem one_in_half {a b c : ℝ} (ha : 1/2 ≤ a) (ha' : a<1) (hb : 1/2 ≤ b) (hb' : b<1)
    (h₁ : Dyadic a c) (h₂ : Dyadic b c) : a=b := by
  obtain ⟨m,rfl⟩ := h₁
  obtain ⟨n,rfl⟩ := h₂
  have hc : 0<c := pos_of_mul_pos_left (by linarith : 0<c*(2:ℝ)^m) (by positivity)
  have step (i j : ℤ) (hij : i<j) : 2*(c*(2:ℝ)^i) ≤ c*(2:ℝ)^j := by
    calc
      _ = c*(2:ℝ)^(i+1) := by rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)) hc.le
  rcases lt_trichotomy m n with h | h | h
  · linarith [step m n h]
  · rw [h]
  · linarith [step n m h]

/-- Two specified dyadic cosets whose values sum to one give at most two ordered splits. -/
theorem two_splits (T : Finset ℝ) (c d : ℝ)
    (fits : ∀ t ∈ T, 0<t ∧ t<1 ∧ Dyadic t c ∧ Dyadic (1-t) d) : T.card ≤ 2 := by
  classical
  have first : (T.filter (fun t => 1/2 ≤ t)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,xa⟩ := Finset.mem_filter.mp hx
    obtain ⟨yt,ya⟩ := Finset.mem_filter.mp hy
    obtain ⟨_,xb,xc,_⟩ := fits x xt
    obtain ⟨_,yb,yc,_⟩ := fits y yt
    exact one_in_half xa xb ya yb xc yc
  have second : (T.filter (fun t => ¬1/2 ≤ t)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,xa⟩ := Finset.mem_filter.mp hx
    obtain ⟨yt,ya⟩ := Finset.mem_filter.mp hy
    obtain ⟨xb,_,_,xc⟩ := fits x xt
    obtain ⟨yb,_,_,yc⟩ := fits y yt
    have h := one_in_half (by linarith : 1/2 ≤ 1-x) (by linarith : 1-x<1)
      (by linarith : 1/2 ≤ 1-y) (by linarith : 1-y<1) xc yc
    linarith
  have hh := Finset.card_filter_add_card_filter_not (s := T) (fun t => 1/2 ≤ t)
  omega

/-- The six-entry signed prediction bound from the three nonzero opposite products. -/
theorem six_dyadic_predictions (T : Finset ℝ) (c d : ℝ)
    (fits : ∀ t ∈ T, t ≠ 0 ∧ t ≠ 1 ∧ Dyadic |t| c ∧ Dyadic |1-t| d) :
    T.card ≤ 6 := by
  classical
  let N := T.filter (· < 0)
  let M := T.filter (fun x => 0<x ∧ x<1)
  let P := T.filter (1 < ·)
  have one : Dyadic 1 1 := ⟨0,by norm_num⟩
  have hm : M.card ≤ 2 := by
    apply two_splits M c d
    intro t ht
    obtain ⟨xt,h₀,h₁⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,_,hx,hy⟩ := fits t xt
    simpa [abs_of_pos h₀,abs_of_pos (by linarith : 0<1-t)] using And.intro h₀ (And.intro h₁ (And.intro hx hy))
  have hn : N.card ≤ 2 := by
    let f := fun t : ℝ => 1/(1-t)
    have inj : Set.InjOn f (N : Set ℝ) := by
      intro x _ y _ eq
      have hh : (1-x)⁻¹=(1-y)⁻¹ := by simpa [f,one_div] using eq
      have := inv_injective hh
      linarith
    rw [← Finset.card_image_of_injOn inj]
    apply two_splits _ (1/d) (c/d)
    intro site hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨xt,hneg⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,_,hx,hy⟩ := fits t xt
    have hd : 0<1-t := by linarith
    rw [abs_of_neg hneg] at hx
    rw [abs_of_pos hd] at hy
    have hsub : 1-f t = (-t)/(1-t) := by dsimp [f]; field_simp [hd.ne']; ring
    exact ⟨one_div_pos.mpr hd, (div_lt_one hd).mpr (by linarith),
      quotient_dyadic one hy, hsub ▸ quotient_dyadic hx hy⟩
  have hp : P.card ≤ 2 := by
    let f := fun t : ℝ => 1/t
    have inj : Set.InjOn f (P : Set ℝ) := by
      intro x _ y _ eq
      apply inv_injective
      simpa [f,one_div] using eq
    rw [← Finset.card_image_of_injOn inj]
    apply two_splits _ (1/c) (d/c)
    intro site hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨xt,hbig⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,_,hx,hy⟩ := fits t xt
    have ht₀ : 0<t := by linarith
    rw [abs_of_pos ht₀] at hx
    rw [abs_of_neg (by linarith : 1-t<0)] at hy
    have hsub : 1-f t = (-(1-t))/t := by dsimp [f]; field_simp [ht₀.ne']; ring
    exact ⟨one_div_pos.mpr ht₀, (div_lt_one ht₀).mpr hbig,
      quotient_dyadic one hx, hsub ▸ quotient_dyadic hy hx⟩
  have inside : T ⊆ N ∪ M ∪ P := by
    intro t ht
    obtain ⟨h₀,h₁,_,_⟩ := fits t ht
    simp only [N,M,P,Finset.mem_union,Finset.mem_filter,ht,true_and]
    rcases lt_or_gt_of_ne h₀ with h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_gt_of_ne h₁ with v | v
      · exact Or.inl (Or.inr ⟨h,v⟩)
      · exact Or.inr v
  have hnm := Finset.card_union_le N M
  have hall := Finset.card_union_le (N ∪ M) P
  have hle := Finset.card_le_card inside
  omega

end TwoProbeClosurePencilAreas
