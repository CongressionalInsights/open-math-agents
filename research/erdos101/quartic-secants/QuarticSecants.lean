import Mathlib

/-! Secant identities for polynomial graphs in the real affine plane. -/

namespace QuarticSecants

open Polynomial

/-- The quotient of a polynomial by the monic linear factor at a coordinate. -/
noncomputable def quotientAt (p : ℝ[X]) (a : ℝ) : ℝ[X] :=
  p /ₘ (X - C a)

theorem eval_sub_at (p : ℝ[X]) (a x : ℝ) :
    p.eval x - p.eval a = (x - a) * (quotientAt p a).eval x := by
  have h := modByMonic_add_div p (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  have he := congrArg (fun r : ℝ[X] => r.eval x) h
  simpa [quotientAt, eval_add, eval_mul, eval_sub, sub_eq_iff_eq_add, add_comm] using he.symm

/-- Interpolating a chord leaves a product whose target is fixed at the chosen point. -/
theorem secant_remainder (p : ℝ[X]) (a b u m k : ℝ) (hab : a ≠ b)
    (ha : p.eval a = m * a + k) (hb : p.eval b = m * b + k) :
    p.eval u - (m*u+k) = (u-a)*(u-b)*(quotientAt (quotientAt p a) b).eval u := by
  have h₁ := eval_sub_at p a b
  rw [ha, hb] at h₁
  have hs : (quotientAt p a).eval b = m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab.symm)
    linarith only [h₁, show m*b+k-(m*a+k) = (b-a)*m by ring]
  have h₂ := eval_sub_at p a u
  have h₃ := eval_sub_at (quotientAt p a) b u
  rw [ha] at h₂
  rw [hs] at h₃
  linear_combination h₂ + (u-a)*h₃

/-- A list of actual slopes is bounded by any finite set of certificates recovering a
distinct horizontal coordinate on each secant. -/
theorem slopes_le_certificates {ι : Type*} (L : Finset ℝ) (T : Finset ι)
    (coord : ι → ℝ) (f : ℝ → ℝ) (u v : ℝ)
    (h : ∀ m ∈ L, ∃ c ∈ T, coord c ≠ u ∧ f (coord c) = m*(coord c-u)+v) :
    L.card ≤ T.card := by
  classical
  have h' (m : ↥L) := h m m.property
  choose c hc hu he using h'
  let g (m : ↥L) : ↥T := ⟨c m, hc m⟩
  have hg : Function.Injective g := by
    intro m m' hEq
    have hi : c m = c m' := congrArg Subtype.val hEq
    have hm := he m
    rw [hi, he m'] at hm
    apply Subtype.ext
    exact mul_right_cancel₀ (sub_ne_zero.mpr (hu m')) (add_right_cancel hm.symm)
  simpa using Fintype.card_le_of_injective g hg

/-- At an exterior point, count actual slopes by factorizations of one nonzero target.
A packing theorem can then supply the cardinality of this finite product fiber. -/
theorem off_graph_slope_bound (p : ℝ[X]) (A L P : Finset ℝ) (u v : ℝ)
    (ho : p.eval u ≠ v)
    (hL : ∀ m ∈ L, ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
      p.eval a = m*(a-u)+v ∧ p.eval b = m*(b-u)+v)
    (hP : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      u-a ∈ P ∧ (u-b)*(quotientAt (quotientAt p a) b).eval u ∈ P) :
    L.card ≤ ((P ×ˢ P).filter (fun z => z.1*z.2 = p.eval u-v)).card := by
  classical
  apply slopes_le_certificates _ _ (fun z : ℝ × ℝ => u-z.1) p.eval u v
  intro m hm
  obtain ⟨a, ha, b, hb, hab, h₁, h₂⟩ := hL m hm
  obtain ⟨hx,hy⟩ := hP a ha b hb hab
  have h := secant_remainder p a b u m (v-m*u) hab
    (by rw [h₁]; ring) (by rw [h₂]; ring)
  refine ⟨(u-a,(u-b)*(quotientAt (quotientAt p a) b).eval u), ?_, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hx,hy⟩, ?_⟩
    dsimp
    linear_combination -h
  · dsimp
    rw [sub_sub_cancel]
    intro he
    subst a
    exact ho (by simpa using h₁)
  · dsimp
    simpa only [sub_sub_cancel] using h₁

def quartic (A B C D x : ℝ) : ℝ :=
  x^4 + A*x^3 + B*x^2 + C*x + D

/-- The second divided difference of a monic quartic at three distinct stations. -/
def secondDifference (A B a b u : ℝ) : ℝ :=
  u^2 + a^2 + b^2 + a*b + a*u + b*u + A*(u+a+b) + B

theorem quartic_remainder (A B C D a b u m k : ℝ) (hab : a ≠ b)
    (ha : quartic A B C D a = m*a+k) (hb : quartic A B C D b = m*b+k) :
    quartic A B C D u - (m*u+k) = (u-a)*(u-b)*secondDifference A B a b u := by
  let s := a^3+a^2*b+a*b^2+b^3+A*(a^2+a*b+b^2)+B*(a+b)+C
  have hs : s = m := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    dsimp [s]
    unfold quartic at ha hb
    linear_combination ha - hb
  unfold quartic secondDifference at *
  rw [← hs] at ha ⊢
  dsimp [s] at ha ⊢
  linear_combination ha

/-- A point on the quartic and two other sampled points give a fixed positive norm. -/
theorem quartic_pinned_norm (A B C D a b u m k : ℝ) (hab : a ≠ b)
    (hua : u ≠ a) (hub : u ≠ b) (ha : quartic A B C D a = m*a+k)
    (hb : quartic A B C D b = m*b+k) (hu : quartic A B C D u = m*u+k) :
    let x := 3*a+A+u
    let y := 3*b+A+u
    x^2+x*y+y^2 = 3*(A+u)^2-9*(u^2+A*u+B) ∧ 0 < x^2+x*y+y^2 := by
  have h := quartic_remainder A B C D a b u m k hab ha hb
  rw [hu, sub_self] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hua) (sub_ne_zero.mpr hub))
  dsimp
  constructor
  · unfold secondDifference at hz
    linear_combination 9*hz
  · have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    nlinarith only [hp, sq_nonneg ((3*a+A+u)+(3*b+A+u))]

/-- At a point on the quartic, bound the number of actual slopes by the positive
norm fiber on the original horizontal sample. -/
theorem on_graph_slope_bound (A B C D u : ℝ) (S L : Finset ℝ)
    (hL : ∀ m ∈ L, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ u ≠ a ∧ u ≠ b ∧
      quartic A B C D a = m*(a-u)+quartic A B C D u ∧
      quartic A B C D b = m*(b-u)+quartic A B C D u) :
    L.card ≤ ((S ×ˢ S).filter (fun z =>
      let x := 3*z.1+A+u
      let y := 3*z.2+A+u
      x^2+x*y+y^2 = 3*(A+u)^2-9*(u^2+A*u+B) ∧ 0 < x^2+x*y+y^2)).card := by
  classical
  apply slopes_le_certificates _ _ Prod.fst (quartic A B C D) u (quartic A B C D u)
  intro m hm
  obtain ⟨a, ha, b, hb, hab, hua, hub, h₁, h₂⟩ := hL m hm
  refine ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩, hua.symm, h₁⟩
  exact quartic_pinned_norm A B C D a b u m (quartic A B C D u-m*u) hab hua hub
    (by rw [h₁]; ring) (by rw [h₂]; ring) (by ring)

/-- A complex cube root of unity factors the real quadratic form. -/
theorem norm_product (ω x y : ℂ) (hw : ω^2+ω+1=0) :
    (x-ω*y)*(x-ω^2*y)=x^2+x*y+y^2 := by
  linear_combination ((ω-1)*y^2-x*y)*hw

/-- The two factors recover both inputs. -/
theorem factors_injective (ω : ℂ) (hw : ω ≠ ω^2) :
    Function.Injective (fun p : ℂ × ℂ => (p.1-ω*p.2, p.1-ω^2*p.2)) := by
  rintro ⟨x,y⟩ ⟨v,w⟩ h
  have h₁ : x-ω*y=v-ω*w := congrArg Prod.fst h
  have h₂ : x-ω^2*y=v-ω^2*w := congrArg Prod.snd h
  have hy : y = w := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
    linear_combination h₂ - h₁
  exact Prod.ext (by linear_combination h₁ + ω*hy) hy

/-- The complex factorization bounds the cardinality of any finite norm fiber. -/
theorem norm_pairs_le_products (ω t : ℂ) (S : Finset (ℂ × ℂ)) (P : Finset ℂ)
    (hw : ω^2+ω+1=0) (hd : ω ≠ ω^2)
    (h : ∀ p ∈ S, p.1^2+p.1*p.2+p.2^2 = t ∧ p.1-ω*p.2 ∈ P ∧ p.1-ω^2*p.2 ∈ P) :
    S.card ≤ ((P ×ˢ P).filter (fun z => z.1*z.2 = t)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : ℂ × ℂ => (p.1-ω*p.2, p.1-ω^2*p.2))
  · intro p hp
    obtain ⟨hs,hx,hy⟩ := h p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,
      (norm_product ω p.1 p.2 hw).trans hs⟩
  · exact (factors_injective ω hd).injOn

end QuarticSecants
