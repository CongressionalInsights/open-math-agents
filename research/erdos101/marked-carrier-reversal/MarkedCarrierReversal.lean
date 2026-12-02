import Mathlib

/-! Projective pencil tests and affine projection identities for the two orders
of a marked row change. Points used in the geometric applications are named
separately in the accompanying incidence argument. -/

namespace MarkedCarrierReversal

def wedge {K : Type*} [CommRing K] (x y : K × K) : K := x.1*y.2-x.2*y.1

theorem pencil_brackets {K : Type*} [CommRing K] (u d p v : K × K) :
    wedge u p*wedge d v-wedge d p*wedge u v = wedge u d*wedge p v := by
  unfold wedge
  ring

theorem pencil_incidence_iff {K : Type*} [Field K] (u d p v : K × K)
    (frame : wedge u d ≠ 0) :
    wedge u p*wedge d v=wedge d p*wedge u v ↔ wedge p v=0 := by
  rw [← sub_eq_zero, pencil_brackets, mul_eq_zero]
  simp [frame]

/-- After the forward join, the polynomial for both scores to be reciprocal
factors as a coordinate factor times the missing reverse join. -/
theorem marked_swap_factor {K : Type*} [CommRing K]
    (p w q v : K × K) (forward : wedge p v=0) :
    p.1*w.2*q.1*v.2-p.2*w.1*q.2*v.1 = p.2*v.1*wedge q w := by
  unfold wedge at *
  linear_combination w.2*q.1*forward

theorem swap_from_scores {K : Type*} [Field K]
    (p w q v : K) (hw : w ≠ 0) (hv : v ≠ 0) (forward : p=v) :
    p/w*(q/v)=1 ↔ q=w := by
  subst p
  field_simp [hw, hv]

/-- Equality of the local involutions is independent of the units on the pencil. -/
theorem involution_scale {K : Type*} [Field K] {k p w q v : K} (hk : k ≠ 0) :
    (k*p)*(k*w)=(k*q)*(k*v) ↔ p*w=q*v := by
  have z : k^2 ≠ 0 := pow_ne_zero _ hk
  calc
    _ ↔ k^2*(p*w)=k^2*(q*v) := by constructor <;> intro h <;> linear_combination h
    _ ↔ _ := mul_right_inj' z

theorem swapped_iff_same_involution {K : Type*} [Field K] {p w q v : K}
    (hp : p ≠ 0) (forward : p=v) : p*w=q*v ↔ q=w := by
  subst v
  rw [mul_comm q p, mul_right_inj' hp, eq_comm]


/-- For a particular pivot, membership among the directions in its own
involution class is exactly the existence of a different reversed partner. -/
theorem marked_class_iff {S K : Type*} [Field K] [DecidableEq K] (rows : Finset S)
    (F G : S → K) {b : S} (hb : b ∈ rows) (hf : F b ≠ 0)
    (unique : Set.InjOn G (↑rows : Set S)) :
    (∃ c ∈ rows, c ≠ b ∧ G c=F b ∧ F c=G b) ↔
      F b ≠ G b ∧ F b ∈ (rows.filter (fun s => F s*G s=F b*G b)).image G := by
  classical
  constructor
  · rintro ⟨c,hc,ne,forward,backward⟩
    refine ⟨fun h => ne (unique hc hb (forward.trans h)), Finset.mem_image.mpr ⟨c, ?_, forward⟩⟩
    exact Finset.mem_filter.mpr ⟨hc, by rw [forward, backward, mul_comm]⟩
  · rintro ⟨ne, found⟩
    obtain ⟨c, box, forward⟩ := Finset.mem_image.mp found
    obtain ⟨hc, same⟩ := Finset.mem_filter.mp box
    refine ⟨c,hc,fun eq => ne (eq ▸ forward.symm), forward, ?_⟩
    exact (swapped_iff_same_involution hf forward.symm).mp same.symm

theorem exchanged_directions {K : Type*} [Field K] {h x : K} (hh : h ≠ 0) (hx : x ≠ 0) :
    h/(h/x)=x := by field_simp

theorem involution_fixed {K : Type*} [Field K] {h x : K} (hx : x ≠ 0) :
    h/x=x ↔ x^2=h := by rw [div_eq_iff hx, sq, eq_comm]

/-- The two marked returns have different terminal slopes precisely by this determinant. -/
theorem terminal_difference {K : Type*} [CommRing K] {ma mb mc ta tb tc u v w : K}
    (forward : ma*v+ta=mb*u+tb) (backward : ma*w+ta=mc*u+tc) :
    ma*((mc*v+tc)-(mb*w+tb))=(mc-ma)*(tb-ta)-(mb-ma)*(tc-ta) := by
  linear_combination mc*forward-mb*backward

def projectionSlope {K : Type*} [Field K] (x : K) := 1-1/x

def projectionOffset {K : Type*} [Field K] (x y : K) := y/x

theorem pivot_determinant {K : Type*} [Field K] {a b c : K} (A B C : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a*b*c*((projectionSlope c-projectionSlope a)*(projectionOffset b B-projectionOffset a A)
      -(projectionSlope b-projectionSlope a)*(projectionOffset c C-projectionOffset a A))
       = -((b-a)*(C-A)-(c-a)*(B-A)) := by
  unfold projectionSlope projectionOffset
  field_simp
  ring

/-- Pappus' incidence in affine coordinates on the two supports x=0 and x=1. -/
theorem two_supports_iff {K : Type*} [Field K] {a b c A B C u v w : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ha' : projectionSlope a ≠ 0)
    (forward : projectionSlope a*v+projectionOffset a A=projectionSlope b*u+projectionOffset b B)
    (backward : projectionSlope a*w+projectionOffset a A=projectionSlope c*u+projectionOffset c C) :
    projectionSlope c*v+projectionOffset c C=projectionSlope b*w+projectionOffset b B ↔
      (b-a)*(C-A)-(c-a)*(B-A)=0 := by
  have e := terminal_difference forward backward
  have det := pivot_determinant A B C ha hb hc
  rw [← e] at det
  constructor
  · intro closes
    rw [sub_eq_zero.mpr closes, mul_zero, mul_zero] at det
    exact neg_eq_zero.mp det.symm
  · intro collinear
    rw [collinear, neg_zero] at det
    have z := (mul_eq_zero.mp det).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hc)
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ha')

/-- With input directions u,z normalized to zero and infinity, the product of
the two marked directions is the coordinate of the affine map's fixed point. -/
theorem fixed_point_product {K : Type*} [Field K] {m t u z v w h : K}
    (first : v=m*u+t) (last : m*w+t=z) (fixed : m*h+t=h) :
    (v-u)*(w-u)*(h-z)=(v-z)*(w-z)*(h-u) := by
  rw [first, ← last]
  linear_combination (u-w)*(m*w+t-u)*fixed

theorem translation_product {K : Type*} [CommRing K] (u z t : K) :
    ((u+t)-u)*((z-t)-u)=((u+t)-z)*((z-t)-z) := by ring

theorem fixed_point_injective {K : Type*} [Field K] {u z h j : K} (frame : u ≠ z)
    (same : (h-u)*(j-z)=(j-u)*(h-z)) : h=j := by
  have e : (u-z)*(h-j)=0 := by linear_combination same
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr frame))

theorem spectrum_factor {K : Type*} [CommRing K] (s t : K) :
    s^2*(t+2)^2-t^2*(s+2)^2=4*(s-t)*(s*t+s+t) := by ring

theorem spectrum_injective {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (eqn : (s/(s+2))^2=(t/(t+2))^2) : s=t := by
  have hs' : s+2 ≠ 0 := by positivity
  have ht' : t+2 ≠ 0 := by positivity
  field_simp at eqn
  have h : 4*(s-t)*(s*t+s+t)=0 := by rw [← spectrum_factor]; linear_combination eqn
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · norm_num at h
    · exact sub_eq_zero.mp h
  · have positive : 0<s*t+s+t := by positivity
    exact (ne_of_gt positive h).elim

theorem spare_pivots {α : Type*} [DecidableEq α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (distinct : a ≠ b) (cap : S.card ≤ 4) :
    (S \ {a,b}).card ≤ 2 := by
  have sub : ({a,b} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  rw [Finset.card_sdiff_of_subset sub]
  simp [distinct]
  omega


/-- Count rows eligible at both ends by their rectangles of marked inputs and outputs. -/
theorem eligible_frame_count {S U X : Type*} [DecidableEq U] [DecidableEq X]
    (rows : Finset S) (frames : Finset (U × X)) (dom : S → Finset U) (ran : S → Finset X)
    (inside : ∀ s ∈ rows, (dom s).product (ran s) ⊆ frames)
    (sizes : ∀ s ∈ rows, (ran s).card=(dom s).card) :
    (∑ f ∈ frames, (rows.filter (fun s => f ∈ (dom s).product (ran s))).card)
      = ∑ s ∈ rows, (dom s).card^2 := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.card_filter]
  have same : frames.filter (fun f => f ∈ (dom s).product (ran s)) = (dom s).product (ran s) := by
    ext f
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hf => ⟨inside s hs hf, hf⟩⟩
  rw [same]
  calc
    _ = (dom s).card*(ran s).card := Finset.card_product (dom s) (ran s)
    _ = _ := by rw [sizes s hs, sq]

theorem eligible_frame_moment {S : Type*} (rows : Finset S) (degree : S → ℕ) :
    (∑ s ∈ rows, degree s)^2 ≤ rows.card * ∑ s ∈ rows, degree s^2 := by
  have h := rows.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℕ)) degree
  simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one] using h


theorem small_weight_bound {T : Type*} (s : Finset T) (f : T → ℕ) (k : ℕ) :
    ∑ t ∈ s, f t ≤ s.card*k + ∑ t ∈ s.filter (fun t => k<f t), f t := by
  classical
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ t ∈ s, (k + if k<f t then f t else 0) := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs <;> omega
    _ = _ := by simp [Finset.sum_add_distrib]

/-- The exceptional total mass is bounded in terms of how many actual
rows occur on many large frames. All thresholds and counts are finite. -/
theorem rich_frame_pin_bound {S T : Type*} [DecidableEq S]
    (rows : Finset S) (frames : Finset T) (I : T → Finset S)
    (inside : ∀ t ∈ frames, I t ⊆ rows) (l k : ℕ) :
    let rich := frames.filter (fun t => l < (I t).card)
    let weight := fun s => (rich.filter (fun t => s ∈ I t)).card
    ∑ t ∈ frames, (I t).card ≤ frames.card*l+rows.card*k+
      (rows.filter (fun s => k<weight s)).card*frames.card := by
  classical
  dsimp only
  let rich := frames.filter (fun t => l < (I t).card)
  let weight := fun s => (rich.filter (fun t => s ∈ I t)).card
  have eq : ∑ t ∈ rich, (I t).card = ∑ s ∈ rows, weight s := by
    calc
      _ = ∑ t ∈ rich, (rows.filter (fun s => s ∈ I t)).card := by
        apply Finset.sum_congr rfl
        intro t ht
        congr 1
        ext s
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨inside t (Finset.mem_filter.mp ht).1 h,h⟩, And.right⟩
      _ = _ := by simp only [weight, Finset.card_filter]; rw [Finset.sum_comm]
  have first := small_weight_bound frames (fun t => (I t).card) l
  change _ ≤ frames.card*l+∑ t ∈ rich, (I t).card at first
  rw [eq] at first
  have second := small_weight_bound rows weight k
  have cap (s : S) : weight s ≤ frames.card :=
    (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
  have third : ∑ s ∈ rows.filter (fun s => k<weight s), weight s ≤
      (rows.filter (fun s => k<weight s)).card*frames.card := by
    calc
      _ ≤ ∑ _s ∈ rows.filter (fun s => k<weight s), frames.card :=
        Finset.sum_le_sum (fun s _ => cap s)
      _ = _ := by simp
  change _ ≤ frames.card*l+rows.card*k+(rows.filter (fun s => k<weight s)).card*frames.card
  omega

/-- A single involution with a majority of the directions must exchange some of them. -/
theorem involution_overlap {T : Type*} [DecidableEq T] (D R X : Finset T)
    (hD : D ⊆ X) (hR : R ⊆ X) (same : D.card=R.card) :
    2*D.card ≤ X.card+(D ∩ R).card := by
  have u := Finset.card_le_card (Finset.union_subset hD hR)
  have v := Finset.card_inter_add_card_union D R
  omega

noncomputable def weight (s k : Bool) : ℝ := (if k then 2 else 1)/(if s then -1 else -3)

noncomputable def send (s k : Bool) (h z : ℝ) := (1-weight s k)*z+weight s k*h

noncomputable def undo (s k : Bool) (h z : ℝ) := (z-weight s k*h)/(1-weight s k)

set_option maxHeartbeats 8000000 in
theorem split_rails_ne {a b c k l r : Bool} {A B C u N : ℝ}
    (split : a ≠ b ∨ b ≠ c) (ab : a=b → A ≠ B) (bc : b=c → B ≠ C) (ac : a=c → A ≠ C)
    (hA : -N ≤ A) (hA' : A ≤ N) (hB : -N ≤ B) (hB' : B ≤ N)
    (hC : -N ≤ C) (hC' : C ≤ N) (start : 6*N<u) :
    send c r C (undo a k A (send b k B u)) ≠ send b r B (undo a l A (send c l C u)) := by
  intro equality
  cases a <;> cases b <;> cases c <;> cases k <;> cases l <;> cases r <;>
    norm_num [send, undo, weight] at * <;>
    first | linarith only [equality, start, hA, hA', hB, hB', hC, hC']
          | exact ab (by linarith only [equality])
          | exact bc (by linarith only [equality])
          | exact ac (by linarith only [equality])

theorem homogeneous_rail {t s A B C u : ℝ} (hs : s ≠ 0) :
    s*((s*u+t*B-t*A)/s)+t*C=s*((s*u+t*C-t*A)/s)+t*B := by
  field_simp
  ring

end MarkedCarrierReversal
