import SweepErdos

/-!
# One test size per tolerance suffices for the original little-o statement
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section


open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Asymptotics Filter

/-- Feed any finite upper bound on the extremal count at size t into all larger sizes. -/
theorem all_larger {m n t : ℕ} (mp : 0 < m) (h : 13*m ≤ t) (le : t ≤ n) :
    extremal n * m^2 ≤ 5*n^2 * extremal t := by
  rw [← Nat.le_div_iff_mul_le (pow_pos mp 2)]
  unfold extremal Erdos101.numLinesWithFourPointMax
  apply csSup_le'
  rintro b ⟨U,sz,fin,cap,rfl⟩
  let S := fin.toFinset
  have e : (S : Set ℝ²) = U := fin.coe_toFinset
  have c : S.card = n := (Set.ncard_eq_toFinset_card U fin).symm.trans sz
  let q := four_lines_finite S
  rw [Nat.le_div_iff_mul_le (pow_pos mp 2),← e,Set.ncard_eq_toFinset_card _ q,← c]
  exact transfer (by rwa [e]) (fun _ g => q.mem_toFinset.mp g) mp h (le.trans_eq c.symm)

theorem compare {n t : ℕ} (h : 13 ≤ t) (le : t ≤ n) :
    extremal n*t^2 ≤ 3125*n^2*extremal t := by
  let m := t / 13
  have mp : 0 < m := Nat.div_pos h (by decide)
  have small : t ≤ 25*m := by
    have w : t < 13*(m+1) := Nat.lt_mul_div_succ _ (by decide)
    omega
  have f := all_larger mp (Nat.mul_div_le t 13) le
  calc
    _ ≤ extremal n * (25*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = 625 * (extremal n*m^2) := by ring
    _ ≤ 625 * (5*n^2*extremal t) := Nat.mul_le_mul_left _ f
    _ = _ := by ring

def SmallOnce : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 13 ≤ t ∧ (extremal t : ℝ) ≤ ε*(t : ℝ)^2

theorem one_test (h : SmallOnce) : type_of% @Erdos101.erdos_101 := by
  apply IsLittleO.of_bound
  intro ε hp
  obtain ⟨t,ht,small⟩ := h (ε/3125) (by positivity)
  filter_upwards [eventually_ge_atTop t] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have p : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  calc
    _ ≤ 3125*(n:ℝ)^2*extremal t := by exact_mod_cast compare ht hn
    _ ≤ 3125*(n:ℝ)^2*(ε/3125*(t:ℝ)^2) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = _ := by ring

theorem equivalent : SmallOnce ↔ (type_of% @Erdos101.erdos_101) := by
  refine ⟨one_test,?_⟩
  intro h ε hp
  obtain ⟨t,ht,b⟩ := ((eventually_ge_atTop 13).and (h.bound hp)).exists
  refine ⟨t,ht,?_⟩
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] using b

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.all_larger
#print axioms OrchardRoots.Sweep.compare
#print axioms OrchardRoots.Sweep.equivalent
