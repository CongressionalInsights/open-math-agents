import BlockMass

/-!
# The determinant potential is bounded below
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

variable {R : Type} [Fintype R] {f : R → Vector2} {w : R → ℝ} {E : Finset R} {d : ℕ}

omit [Fintype R] in
lemma pair_mean {K : ℝ} {u : R → ℝ} (sz : 2 ≤ E.card)
    (ok : ∀ r ∈ E, ∀ s ∈ E, r ≠ s → u r + u s ≤ K) :
    2 * (∑ r ∈ E, u r) ≤ (E.card:ℝ) * K := by
  have big : (2:ℝ) ≤ E.card := by exact_mod_cast sz
  have per (r : R) (hr : r ∈ E) :
      ((E.card:ℝ)-2)*u r + (∑ s ∈ E, u s) ≤ ((E.card:ℝ)-1)*K := by
    have low := sum_le_sum (s := E.erase r) (g := fun _ => K)
      (fun s hs => ok r hr s (mem_erase.mp hs).2 (mem_erase.mp hs).1.symm)
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_erase_of_mem hr,Nat.cast_sub (by omega),Nat.cast_one] at low
    linarith only [low,sum_erase_add E u hr]
  have h := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < E.card-1 by linarith)
  linarith only [h]

lemma entry_log (g : good w) {i j : R} (ne : area (f i) (f j) ≠ 0) :
    Real.log (w i) + Real.log (w j) + Real.log (area (f i) (f j)^2/2) ≤
      Real.log (mass f w) := by
  have a := (g i).1
  have b := (g j).1
  rw [← Real.log_mul a.ne' b.ne',← Real.log_mul (mul_pos a b).ne' (by positivity),
    ← mul_div_assoc]
  exact Real.log_le_log (by positivity) (edge_le g i j)

theorem lower (span : Spans f E) (dp : 2 ≤ d) (sz : d ≤ E.card) :
    ∃ c : ℝ, ∀ w : R → ℝ, good w →
      c + (2/(d:ℝ))*(∑ t ∈ E, Real.log (w t)) ≤ Real.log (mass f w) := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (dp.trans sz)
  let q (z : R × R) := Real.log (area (f z.1) (f z.2)^2/2)
  obtain ⟨z,_,base⟩ := (E ×ˢ E).exists_min_image q ⟨(a,b),mem_product.mpr ⟨ha,hb⟩⟩
  refine ⟨q z,?_⟩
  intro w g
  let u := fun t => Real.log (w t)
  let K := Real.log (mass f w) - q z
  have bound (r : R) (hr : r ∈ E) (s : R) (hs : s ∈ E) (diff : r ≠ s) :
      u r + u s ≤ K := by
    apply le_sub_iff_add_le.mpr
    exact (add_le_add_right (base (r,s) (mem_product.mpr ⟨hr,hs⟩)) _).trans
      (entry_log g (span _ hr _ hs diff))
  have m := pair_mean (dp.trans sz) bound
  have p : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have de : (d:ℝ) ≤ E.card := by exact_mod_cast sz
  have nq : (∑ t ∈ E, u t) ≤ 0 :=
    sum_nonpos (fun t _ => Real.log_nonpos (g t).1.le (g t).2)
  have all : 2/(d:ℝ)*(∑ t ∈ E, u t) ≤ K := calc
    _ ≤ 2/(E.card:ℝ)*(∑ t ∈ E, u t) := by
      exact mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_left (by norm_num) p de) nq
    _ ≤ K := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (p.trans_le de)).mpr (m.trans_eq (mul_comm ..))
  exact add_le_of_le_sub_left (by change _ ≤ K; exact all)

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.lower
