import Mathlib

namespace WitnessTrees

/-- Leaf-to-root charge for two pairs per parent. The forced children are
counted by f, and g counts pairs containing at least one forced child. -/
theorem overlap_charge (r : ℕ) (f g : ℕ → ℕ)
    (pairs : ∀ i, f i ≤ 2 * g i)
    (parents : ∀ i, f i ≤ g i + 2 * f (i+1)) :
    (2/3 : ℚ) * (1-(1/4 : ℚ)^r) * (f 0 : ℚ) ≤
      ∑ i ∈ Finset.range r, (g i : ℚ) := by
  induction r generalizing f g with
  | zero => simp
  | succ r ih =>
    let a : ℚ := (2/3) * (1-(1/4 : ℚ)^r)
    have ha : 0 ≤ a := by
      dsimp [a]
      have h := pow_le_one₀ (show (0:ℚ) ≤ 1/4 by norm_num)
        (show (1:ℚ)/4 ≤ 1 by norm_num) (n := r)
      linarith
    have hb : a ≤ 2 := by
      dsimp [a]
      have h : 0 ≤ (1/4 : ℚ)^r := by positivity
      linarith
    have hp : (f 0 : ℚ) ≤ 2 * g 0 := by exact_mod_cast pairs 0
    have hq : (f 0 : ℚ) ≤ g 0 + 2 * (f 1 : ℚ) := by exact_mod_cast parents 0
    have step : (1/2 + a/4) * (f 0 : ℚ) ≤ g 0 + a*(f 1 : ℚ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hb),
                 mul_nonneg (sub_nonneg.mpr hq) ha]
    have tail := ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i => pairs (i+1)) (fun i => parents (i+1))
    change a * (f 1 : ℚ) ≤ _ at tail
    have coeff : (2/3 : ℚ) * (1-(1/4 : ℚ)^(r+1)) = 1/2 + a/4 := by
      dsimp [a]
      rw [pow_succ]
      ring
    rw [coeff, Finset.sum_range_succ']
    linarith

end WitnessTrees
