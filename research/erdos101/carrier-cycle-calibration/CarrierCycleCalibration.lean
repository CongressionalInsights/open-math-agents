import Mathlib

/-! Root-pencil transport at a fixed start and end, and the exact
three-cycle identity for the positive-density real construction. -/

namespace CarrierCycleCalibration

/-- A projectivity sending zero to F and G to infinity has this representative
when its lower-left entry is normalized to one. -/
noncomputable def row (F G k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![F+k, -F*G; 1, -G]

theorem row_det (F G k : ℝ) : (row F G k).det = -k*G := by
  simp [row, Matrix.det_fin_two]
  ring

theorem observed_transfer {F G k x y : ℝ} (away : x ≠ G) :
    y=((F+k)*x-F*G)/(x-G) ↔ (y-F)*(x-G)=k*x := by
  rw [eq_div_iff (sub_ne_zero.mpr away)]
  constructor <;> intro h <;> linear_combination h

theorem same_parameter {F G k x y : ℝ} (marked : x ≠ 0) :
    (y-F)*(x-G)=k*x ↔ (y-F)*(x-G)/x=k := by
  rw [div_eq_iff marked]

theorem reciprocal_product (P Q b c : ℝ) :
    row P Q b * row Q P c =
    !![(P+b)*(Q+c)-P*Q, -b*P*Q; c, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [row, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem compose_commute_iff {P Q b c : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hb : b ≠ 0) :
    (∃ t : ℝ, t ≠ 0 ∧ (P+b)*(Q+c)-P*Q=t*((P+b)*(Q+c)-P*Q)
      ∧ -b*P*Q=t*(-c*P*Q) ∧ c=t*b) ↔
        b=c ∨ (b=Q-P ∧ c=P-Q) := by
  constructor
  · rintro ⟨t,_ht,diag,off,bot⟩
    have h : (b-t*c)*(P*Q)=0 := by linear_combination -off
    have b' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero hP hQ))
    have factor : (b-c)*(b+c)=0 := by linear_combination b*b'-c*bot
    rcases mul_eq_zero.mp factor with plus | minus
    · exact Or.inl (sub_eq_zero.mp plus)
    · right
      have neg : (t+1)*b=0 := by linear_combination minus-bot
      have tn : t = -1 := by linarith [(mul_eq_zero.mp neg).resolve_right hb]
      rw [tn] at diag
      have cn : c = -b := by linarith
      rw [cn] at diag
      have incl : b*(Q-P-b)=0 := by linear_combination diag/2
      have := (mul_eq_zero.mp incl).resolve_left hb
      constructor <;> linarith
  · rintro (rfl | ⟨rfl,rfl⟩)
    · exact ⟨1, one_ne_zero, by ring, by ring, by ring⟩
    · exact ⟨-1, by norm_num, by ring, by ring, by ring⟩

/-- The exceptional projective pair cannot consist of two orientation-
preserving real maps. Its normalized determinants sum to a negative square. -/
theorem exceptional_det_sum (P Q : ℝ) :
    (row P Q (Q-P)).det + (row Q P (P-Q)).det = -(P-Q)^2 := by
  rw [row_det, row_det]
  ring

theorem exceptional_not_both_positive {P Q : ℝ} :
    ¬ (0 < (row P Q (Q-P)).det ∧ 0 < (row Q P (P-Q)).det) := by
  rintro ⟨h,h'⟩
  nlinarith [exceptional_det_sum P Q, sq_nonneg (P-Q)]

/-- All affine graph branches at the frame send u to z. The slopes in
this order have a product which yields identity on every actual direction. -/
def step {K : Type*} [CommRing K] (l u z x : K) := z+l*(u-x)

theorem three_cycle (u z x : ℚ) :
    step (-1) u z (step 2 u z (step (1/2) u z x))=x := by
  unfold step
  ring

theorem shifted_indices (N r u t i j k : ℚ)
    (second : j = i+(t+3*r-u)/2) (third : k=j+u+t/2) :
    u/2-3*N/2-i-r = -3*N/2+(t+r)/2-j ∧
    2*u+4*N+2*j-r = 4*N+2*k-t-r ∧
    -u+5*N+2*k-r = 5*N+2*t+2*r+2*i := by
  rw [third, second]
  constructor
  · ring
  · constructor <;> ring

theorem two_station_difference {K : Type*} [CommRing K]
    (m n r s h k l u b c : K) :
    r*(m*u+h*b)+l*c-(s*(n*u+k*c)+l*b)
    = (r*m-s*n)*u+(r*h-l)*b+(l-s*k)*c := by ring

/-- If each spoiled short cycle can be charged to a different bad edge,
a strict excess of marked vertices supplies an intact cycle. -/
theorem intact_short_cycle {C : Type*} (cycles spoiled : Finset C) (length : C → ℕ)
    (L bad : ℕ) (bound : ∀ c ∈ cycles, length c ≤ L) (budget : spoiled.card ≤ bad)
    (large : L*bad < ∑ c ∈ cycles, length c) : ∃ c ∈ cycles, c ∉ spoiled := by
  by_contra! h
  have incl : cycles ⊆ spoiled := h
  have cap : (∑ c ∈ cycles, length c) ≤ cycles.card*L := by
    calc
      _ ≤ ∑ _c ∈ cycles, L := Finset.sum_le_sum bound
      _ = _ := by simp
  have cards := (Finset.card_le_card incl).trans budget
  have product := Nat.mul_le_mul_right L cards
  rw [Nat.mul_comm L bad] at large
  omega

/-- Count actual reciprocals after certifying a single involution on observed
edges. Every nonreciprocal vertex is a mismatch, precedes one, or is fixed. -/
theorem fitted_involution_count {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α ≃ α) (T : α → α) (closed : ∀ x ∈ S, p x ∈ S)
    (square : ∀ x, T (T x)=x) (two : (S.filter (fun x => T x=x)).card ≤ 2) :
    S.card ≤ (S.filter (fun x => p (p x)=x ∧ p x ≠ x)).card +
      2*(S.filter (fun x => p x ≠ T x)).card + 2 := by
  classical
  let bad := S.filter (fun x => p x ≠ T x)
  let pred := S.filter (fun x => p x ∈ bad)
  let fixed := S.filter (fun x => T x=x)
  let swapped := S.filter (fun x => p (p x)=x ∧ p x ≠ x)
  have fits {x} (hx : x ∈ S) (good : x ∉ bad) : p x=T x := by
    by_contra ne
    exact good (Finset.mem_filter.mpr ⟨hx,ne⟩)
  have inc : pred.image p ⊆ bad := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  have cap : pred.card ≤ bad.card := by
    calc
      _ = (pred.image p).card := (Finset.card_image_of_injective pred p.injective).symm
      _ ≤ _ := Finset.card_le_card inc
  have cover : S ⊆ swapped ∪ fixed ∪ bad ∪ pred := by
    intro x hx
    simp only [Finset.mem_union]
    by_cases lost : x ∈ bad
    · exact Or.inl (Or.inr lost)
    by_cases nextLost : p x ∈ bad
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx,nextLost⟩)
    have first := fits hx lost
    have second := fits (closed x hx) nextLost
    by_cases loop : p x=x
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx,first.symm.trans loop⟩)))
    · have twice : p (p x)=x := by rw [second,first,square]
      exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hx,twice,loop⟩)))
  have a := Finset.card_le_card cover
  have b := Finset.card_union_le swapped fixed
  have c := Finset.card_union_le (swapped ∪ fixed) bad
  have d := Finset.card_union_le (swapped ∪ fixed ∪ bad) pred
  change fixed.card ≤ 2 at two
  change S.card ≤ swapped.card+2*bad.card+2
  omega

end CarrierCycleCalibration
