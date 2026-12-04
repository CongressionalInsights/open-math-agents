import Mathlib

/-! Finite ingredients for a Boolean-slice table and a family of four-line rectangles. -/
namespace TrimmedRowsSharedSpectra

/-- Neighbors of one exceptional row are precisely the q-subsets containing its support. -/
theorem slice_row_degree {α : Type*} [DecidableEq α] (S ground : Finset α) (q : ℕ)
    (sub : S ⊆ ground) (fits : S.card ≤ q) :
    ((ground.powersetCard q).filter (S ⊆ ·)).card =
      (ground.card-S.card).choose (q-S.card) :=
  Finset.card_filter_powersetCard_subset S ground q sub fits

/-- The degree on the other side is the number of choices from the complement of a column. -/
theorem slice_column_degree {α : Type*} [DecidableEq α] (Z ground : Finset α) (s : ℕ)
    (hz : Z ⊆ ground) :
    ((ground \ Z).powersetCard s).card = (ground.card-Z.card).choose s := by
  rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hz]

/-- The bridge chord meets the cusp at the two designated parameters and their negative sum. -/
theorem bridge_secant (t y : ℝ) :
    t^3 - ((1-(t-y))*y^3+(t-y)*(y+1)^3) = (t-y)*(t-y-1)*(t+2*y+1) := by ring

/-- Keeping all records into the outputs of a given row preserves this amount of mass. -/
theorem trimmed_output_mass {α : Type*} (B : Finset α) (degree : α → ℕ) (k : ℕ)
    (rich : ∀ b ∈ B, k ≤ degree b) : B.card*k ≤ ∑ b ∈ B, degree b := by
  calc
    B.card*k = ∑ _b ∈ B, k := by simp
    _ ≤ _ := Finset.sum_le_sum rich

/-- A line's intercept on the fixed chord distinguishes the signed ratio of its two steps. -/
theorem fixed_chord_ratio_injective {r s : ℝ} (hr : 1-r ≠ 0) (hs : 1-s ≠ 0)
    (same : 1/(1-r) = 1/(1-s)) : r=s := by
  field_simp [hr,hs] at same
  linarith

/-- Each partner on an even-parity bit state sees the same squared normalized direction. -/
theorem squared_direction {x y t : ℝ} (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    (y*t/x)^2=t^2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> ring

/-- A flip in each of the two blocks contributes one sign, so their product records parity. -/
theorem sign_product {α : Type*} (S : Finset α) (x y : α → ℝ) :
    (∏ i ∈ S, (x i * y i)) = (∏ i ∈ S, x i) * ∏ i ∈ S, y i :=
  Finset.prod_mul_distrib

/-- Ordinary binary payloads have three possible sums at one level and four at the other. -/
theorem binary_supports :
    (({0,1} : Finset ℕ) ×ˢ ({0,1} : Finset ℕ)).image (fun p => p.1+p.2) =
      {0,1,2} ∧
    (({0,1} : Finset ℕ) ×ˢ ({0,1} : Finset ℕ)).image (fun p => p.1+2*p.2) =
      {0,1,2,3} := by decide

/-- The two payload halves exchange their three- and four-value supports at the two levels. -/
theorem payload_gain (n : ℕ) :
    (4:ℝ)^(2*n) / (3^n*4^n) = (4/3 : ℝ)^n := by
  rw [show 2*n = n+n by omega, pow_add, div_pow]
  field_simp

/-- Reading a binary pair from its unequal weighted sum, used for the cap at infinity. -/
theorem binary_step_recovery {c d : ℝ} (hc : 0 < c) (hd : c < d) {a b x y : ℝ}
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1)
    (same : c*a+d*b=c*x+d*y) : a=x ∧ b=y := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at * <;> linarith

/-- Independent coordinate positions inject the points of a Boolean affine slice into a cube. -/
theorem boolean_affine_occupancy {P : Type*} (B : Finset P) (k : ℕ)
    (coords : P → (Fin k → Bool)) (injective : Set.InjOn coords (B : Set P)) :
    B.card ≤ 2^k := by
  classical
  calc
    B.card = (B.image coords).card := (Finset.card_image_of_injOn injective).symm
    _ ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ _
    _ = 2^k := by simp

/-- Two readings signed independently from one magnitude still use at most four profiles per magnitude. -/
theorem joint_direction_card {V : Type*} (columns : Finset V) (times : Finset ℝ)
    (t x y : V → ℝ) (ht : ∀ v ∈ columns, t v ∈ times)
    (hx : ∀ v ∈ columns, x v = 1 ∨ x v = -1)
    (hy : ∀ v ∈ columns, y v = 1 ∨ y v = -1) :
    (columns.image (fun v => (x v*t v,y v*t v))).card ≤ 4*times.card := by
  classical
  let signs : Finset ℝ := {1,-1}
  have hsign : signs.card = 2 := by norm_num [signs]
  let vals := ((signs ×ˢ signs) ×ˢ times).image (fun p => (p.1.1*p.2,p.1.2*p.2))
  have sub : columns.image (fun v => (x v*t v,y v*t v)) ⊆ vals := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have sx : x v ∈ signs := by simpa [signs] using hx v hv
    have sy : y v ∈ signs := by simpa [signs] using hy v hv
    exact Finset.mem_image.mpr ⟨((x v,y v), t v),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨sx,sy⟩,ht v hv⟩,rfl⟩
  calc
    _ ≤ vals.card := Finset.card_le_card sub
    _ ≤ ((signs ×ˢ signs) ×ˢ times).card := Finset.card_image_le
    _ = 4*times.card := by simp [Finset.card_product, hsign]

end TrimmedRowsSharedSpectra
