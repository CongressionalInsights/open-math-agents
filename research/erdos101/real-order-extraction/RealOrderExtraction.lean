import Mathlib

namespace RealOrderExtraction

/-- One mixed two-by-two minor on a line between two decomposable tensors. -/
theorem mixed_segre_minor {F : Type*} [CommRing F] (a b c d e f g h l m : F) :
    (l*a*e+m*c*g)*(l*b*f+m*d*h) - (l*a*f+m*c*h)*(l*b*e+m*d*g)
      = l*m*(a*d-b*c)*(e*h-f*g) := by ring

/-- Independent row and column coordinates rule out a third rank-one point on the secant. -/
theorem mixed_segre_ne_zero {F : Type*} [Field F] (a b c d e f g h l m : F)
    (hl : l ≠ 0) (hm : m ≠ 0) (h₁ : a*d-b*c ≠ 0) (h₂ : e*h-f*g ≠ 0) :
    (l*a*e+m*c*g)*(l*b*f+m*d*h) ≠ (l*a*f+m*c*h)*(l*b*e+m*d*g) := by
  apply sub_ne_zero.mp
  rw [mixed_segre_minor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hl hm) h₁) h₂

/-- Coordinates of the third powers and mixed cubic entries on an actual cuspidal chord. -/
theorem cusp_opposite_pair (s b c : ℝ) (hs : b+c = -s) :
    (b^3+c^3, b*c^3+c*b^3) = (-s^3+3*s*(b*c), (b*c)*(s^2-2*(b*c))) := by
  have h : s = -(b+c) := by linarith
  rw [h]
  apply Prod.ext <;> dsimp <;> ring

/-- Four different chord parameters span the four cusp-row coordinates. -/
theorem four_cusp_evaluations (s a b c d : ℝ) (params : Finset ℝ)
    (size : 4 ≤ params.card)
    (vanish : ∀ t ∈ params, a+b*t+c*(t*(s^2-2*t))+d*t^3 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  classical
  let v : Fin 4 → ℝ := ![a, b+c*s^2, -2*c, d]
  let p := Polynomial.ofFn 4 v
  have hdeg : p.natDegree < 4 := Polynomial.ofFn_natDegree_lt (by decide) v
  have hpoly : p=0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p params (by
    intro t ht
    calc
      p.eval t = a+b*t+c*(t*(s^2-2*t))+d*t^3 := by
        simp [p, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_monomial, Fin.sum_univ_succ, v]
        ring
      _ = 0 := vanish t ht) (by omega)
  have hv : v=0 := Polynomial.injective_ofFn 4 (hpoly.trans (Polynomial.ofFn_zero 4).symm)
  have hc : -2*c=0 := congrFun hv 2
  have hc' : c=0 := by linarith
  have hb : b+c*s^2=0 := congrFun hv 1
  exact ⟨congrFun hv 0, by simpa [hc'] using hb, hc', congrFun hv 3⟩

/-- A packet triple confined to one record per member of its first packet is light. -/
theorem light_packet {E A : Type*} (records : Finset E) (packet : Finset A) (tag : E → A)
    (lands : Set.MapsTo tag (↑records) (↑packet))
    (unique : Set.InjOn tag (↑records)) : records.card ≤ packet.card :=
  Finset.card_le_card_of_injOn tag lands unique

/-- Count strict cuts of a set of ordered gaps by either the gap or the cut. -/
theorem cut_count {E : Type*} (edges : Finset E) (lo hi : E → ℕ) (n : ℕ)
    (h : ∀ e ∈ edges, hi e ≤ n) :
    ∑ e ∈ edges, (hi e - lo e) =
      ∑ i ∈ Finset.range n, (edges.filter (fun e => lo e ≤ i ∧ i < hi e)).card := by
  classical
  let rel (e : E) (i : ℕ) := lo e ≤ i ∧ i < hi e
  have row (e : E) (he : e ∈ edges) :
      (Finset.range n).bipartiteAbove rel e = Finset.Ico (lo e) (hi e) := by
    ext i
    have hn := h e he
    simp [Finset.bipartiteAbove, rel]
    omega
  calc
    _ = ∑ e ∈ edges, ((Finset.range n).bipartiteAbove rel e).card := by
      apply Finset.sum_congr rfl
      intro e he
      simp [row e he]
    _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel

/-- The side of an intersection is determined by the slope and separator-height orders. -/
theorem crossing_side (a b c d x : ℝ) (hne : a ≠ c) (meet : a*x+b=c*x+d) :
    x < 0 ↔ 0 < (a-c)*(b-d) := by
  have hd : b-d = -(a-c)*x := by linear_combination meet
  have h : (a-c)*(b-d) = (a-c)^2*(-x) := by rw [hd]; ring
  rw [h, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  exact neg_pos.symm

/-- A height bin and its distinct marked same-bank pairs give a square-root occupancy bound. -/
theorem ordered_cell_budget (e r w : ℝ) (he : 0 ≤ e) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (bin : e ≤ w) (pairs : 2*e ≤ r^2) : e ≤ r*Real.sqrt (w/2) := by
  have hsq := Real.sq_sqrt (show 0 ≤ w/2 by positivity)
  have h : e^2 ≤ (r*Real.sqrt (w/2))^2 := calc
    e^2 ≤ r^2*(w/2) := by
      nlinarith [mul_le_mul_of_nonneg_left bin he, mul_le_mul_of_nonneg_right pairs hw]
    _ = _ := by rw [mul_pow, hsq]
  exact (sq_le_sq₀ he (by positivity)).mp h

/-- Cells ordered the same way share no opposite-bank mark, so the charge sums only once. -/
theorem ordered_band_budget {I : Type*} (cells : Finset I) (e r : I → ℝ) (n w : ℝ)
    (hw : 0 ≤ w) (marks : ∑ i ∈ cells, r i ≤ n)
    (h : ∀ i ∈ cells, 0 ≤ e i ∧ 0 ≤ r i ∧ e i ≤ w ∧ 2*e i ≤ (r i)^2) :
    ∑ i ∈ cells, e i ≤ n*Real.sqrt (w/2) := by
  calc
    _ ≤ ∑ i ∈ cells, r i*Real.sqrt (w/2) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨he, hr, hb, hp⟩ := h i hi
      exact ordered_cell_budget _ _ _ he hr hw hb hp
    _ = (∑ i ∈ cells, r i)*Real.sqrt (w/2) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right marks (Real.sqrt_nonneg _)

/-- Slope and height on the near-tangent cubic control in terms of integer-sum packets. -/
theorem tangent_packet_coefficients (i j ε : ℝ) :
    ((1+i*ε)^2+(1+i*ε)*(1+j*ε)+(1+j*ε)^2,
     (1+i*ε)*(1+j*ε)*(-2-(i+j)*ε)) =
    (3+3*(i+j)*ε+((i+j)^2-i*j)*ε^2,
     -2-3*(i+j)*ε-((i+j)^2+2*i*j)*ε^2-(i+j)*i*j*ε^3) := by
  apply Prod.ext <;> dsimp <;> ring

/-- Two successive same-side edges followed by an opposite-side chord force a turn. -/
theorem split_turn (u v w a b c : ℝ)
    (h₁ : 0 < (v-u)*(b-a)) (h₂ : 0 < (w-v)*(c-b)) (h₃ : (w-u)*(c-a) < 0) :
    (u<v ∧ w<v) ∨ (v<u ∧ v<w) := by
  rcases mul_pos_iff.mp h₁ with h₁ | h₁ <;>
    rcases mul_pos_iff.mp h₂ with h₂ | h₂ <;>
    rcases mul_neg_iff.mp h₃ with h₃ | h₃ <;>
    first | left; constructor <;> linarith | right; constructor <;> linarith

/-- No five straight carriers put the cycle intersections on the left of a separator
and those of its complementary cycle on the right. -/
theorem no_split_pentagon (b a : Fin 5 → ℝ)
    (left : ∀ i : Fin 5, 0 < (b (i+1)-b i)*(a (i+1)-a i))
    (right : ∀ i : Fin 5, (b (i+2)-b i)*(a (i+2)-a i) < 0) : False := by
  have t (i : Fin 5) : (b i < b (i+1) ∧ b (i+2) < b (i+1)) ∨
      (b (i+1) < b i ∧ b (i+1) < b (i+2)) := by
    apply split_turn _ _ _ (a i) (a (i+1)) (a (i+2)) (left i)
    · simpa [add_assoc] using left (i+1)
    · exact right i
  have u₀ := t 0
  have u₁ := t 1
  have u₂ := t 2
  have u₃ := t 3
  have u₄ := t 4
  norm_num at u₀ u₁ u₂ u₃ u₄
  grind

end RealOrderExtraction
