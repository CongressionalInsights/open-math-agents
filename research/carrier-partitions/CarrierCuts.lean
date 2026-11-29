import Mathlib

namespace CarrierCuts

/-- Cuts are numbered by the rank immediately to their left. -/
def splits (i j k : ℕ) := (Finset.Ico i j) ×ˢ (Finset.Ico j k)

theorem split_count (i j k : ℕ) : (splits i j k).card = (j-i)*(k-j) := by
  simp [splits]

theorem gap_bound (a b h : ℕ) (ha : h < a) (hb : h < b) :
    (h+1)^2 ≤ a*b := by
  rw [pow_two]
  exact Nat.mul_le_mul ha hb

/-- Summing over all original lines counts exactly the surviving triples per cut. -/
theorem total_retention {E C : Type*} [DecidableEq C] (lines : Finset E)
    (cuts : Finset C) (valid : E → Finset C) (h : ∀ e ∈ lines, valid e ⊆ cuts) :
    ∑ c ∈ cuts, (lines.filter (fun e => c ∈ valid e)).card =
      ∑ e ∈ lines, (valid e).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (h e he)]

/-- Determinant for a chord of the real cuspidal cubic. -/
theorem cusp_orient (a b c : ℝ) :
    (b-a)*(c^3-a^3)-(b^3-a^3)*(c-a) = (b-a)*(c-a)*(c-b)*(c+a+b) := by ring

/-- A shared normal direction witnesses opposite views across a twin secant. -/
theorem translate_orient (x y u v d s : ℝ) :
    ((x+s)-x)*(v-y)-((y+s*d)-y)*(u-x) = s*((v-d*u)-(y-d*x)) := by ring

/-- Compress the extreme row and column while preserving each surviving sum. -/
theorem compress (S L U a b da db : ℤ) (hl : L < S) (hu : S < U)
    (ha : 0 ≤ da) (ha' : da ≤ a) (hb : 0 ≤ db) (hb' : db ≤ b) :
    L-a < S-da+db ∧ S-da+db < U+b := by omega

theorem odd_rectangle (s h : ℤ) :
    (3*s+h)*(3*s+h+1) - (s+3*h)^2 = 8*s^2+3*s+h-8*h^2 := by ring

theorem even_rectangle (s h : ℤ) :
    (3*s+h)^2 - (s+3*h-2)*(s+3*h-1) = 8*s^2+3*s-2+9*h-8*h^2 := by ring

theorem integer_peak (h : ℤ) : h-8*h^2 ≤ 0 ∧ 9*h-8*h^2 ≤ 1 := by
  rcases le_or_gt h 0 with hn | hp
  · constructor <;> nlinarith [sq_nonneg h]
  · have h1 : 1 ≤ h := by omega
    have h2 : 0 ≤ (h-1)*(8*h-1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith

/-- The optimized even and odd rectangle counts for m=4s. -/
theorem balanced_counts (s t : ℤ) (hs : 1 ≤ s) (ht : 0 ≤ t) :
    t^2 - max 0 (3*t-8*s-2)*(max 0 (3*t-8*s-2)+1) ≤ 8*s^2+3*s ∧
    t*(t+1) - (max 0 (3*t-8*s))^2 ≤ 8*s^2+3*s := by
  have hp := integer_peak (t-3*s)
  constructor
  · by_cases hd : 0 ≤ 3*t-8*s-2
    · rw [max_eq_right hd]
      nlinarith [even_rectangle s (t-3*s)]
    · rw [max_eq_left (le_of_not_ge hd)]
      have h : 0 ≤ (8*s+1-3*t)*(8*s+1+3*t) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg s]
  · by_cases hd : 0 ≤ 3*t-8*s
    · rw [max_eq_right hd]
      nlinarith [odd_rectangle s (t-3*s)]
    · rw [max_eq_left (le_of_not_ge hd)]
      have h : 0 ≤ (8*s-3*t)*(8*s+3*t) := mul_nonneg (by omega) (by omega)
      nlinarith [sq_nonneg s]

theorem odd_attained (s : ℤ) (hs : 1 ≤ s) :
    (3*s)*(3*s+1) - (max 0 (3*(3*s)-8*s))^2 = 8*s^2+3*s := by
  rw [max_eq_right (by omega)]
  ring

#print axioms balanced_counts
#print axioms odd_attained
#print axioms compress
#print axioms integer_peak
#print axioms split_count
#print axioms total_retention
#print axioms cusp_orient
#print axioms translate_orient
end CarrierCuts
