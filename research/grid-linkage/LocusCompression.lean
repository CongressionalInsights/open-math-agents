import Mathlib

namespace LocusCompression

/-- Pool distinct carriers by a repeated component. Small components pay their
pair capacity; for larger ones the uniform geometric bound and the pair
capacity together cost at most q times their total occupancy. -/
theorem repeated_component_pool {ι L : Type*} [DecidableEq L]
    (lo hi : Finset ι) (lines : ι → Finset L) (w : ι → ℕ) (K q S : ℕ)
    (pairBound : ∀ i, (lines i).card ≤ w i * w i)
    (small : ∀ i ∈ lo, w i ≤ K)
    (geom : ∀ i ∈ hi, (lines i).card ≤ q*q)
    (mass : ∑ i ∈ hi, w i ≤ S) :
    ((lo.biUnion lines) ∪ (hi.biUnion lines)).card ≤ lo.card*(K*K) + q*S := by
  have low : (lo.biUnion lines).card ≤ lo.card*(K*K) := by
    calc
      _ ≤ ∑ i ∈ lo, (lines i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ lo, K*K := Finset.sum_le_sum fun i hi' =>
        (pairBound i).trans (Nat.mul_le_mul (small i hi') (small i hi'))
      _ = _ := by simp
  have high : (hi.biUnion lines).card ≤ q*S := by
    calc
      _ ≤ ∑ i ∈ hi, (lines i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ hi, q*w i := by
        apply Finset.sum_le_sum
        intro i hi'
        rcases le_total (w i) q with h | h
        · exact (pairBound i).trans (Nat.mul_le_mul_right _ h)
        · exact (geom i hi').trans (Nat.mul_le_mul_left _ h)
      _ = q * ∑ i ∈ hi, w i := (Finset.mul_sum ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ mass
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add low high)

/-- Charge each three-component tuple to its two largest occupancies. For each
ordered pair the possible third components have bounded multiplicity. The two
line bounds below are the capacity of the smaller pair and the local geometric
saving at the largest scale, respectively. -/
theorem ranked_completion_pool {ι κ : Type*} (I : Finset ι)
    (third : ι → ι → Finset κ) (w : ι → ℝ) (lines : ι → ι → κ → ℝ)
    (D : ℕ) (e : ℝ) (he : 0 ≤ e) (hw : ∀ i ∈ I, 0 ≤ w i)
    (degreeBound : ∀ i ∈ I, ∀ j ∈ I, (third i j).card ≤ D)
    (capacity : ∀ i ∈ I, ∀ j ∈ I, ∀ t ∈ third i j, lines i j t ≤ w j * w j)
    (saving : ∀ i ∈ I, ∀ j ∈ I, ∀ t ∈ third i j,
      lines i j t ≤ (e*w i)*(e*w i)) :
    ∑ i ∈ I, ∑ j ∈ I, ∑ t ∈ third i j, lines i j t ≤
      D*e*(∑ i ∈ I, w i)^2 := by
  have pair : ∀ i ∈ I, ∀ j ∈ I,
      ∑ t ∈ third i j, lines i j t ≤ D*e*w i*w j := by
    intro i hi j hj
    have hn := mul_nonneg he (hw i hi)
    calc
      _ ≤ ∑ _t ∈ third i j, (e*w i)*w j := by
        apply Finset.sum_le_sum
        intro t ht
        rcases le_total (w j) (e*w i) with h | h
        · exact (capacity i hi j hj t ht).trans (mul_le_mul_of_nonneg_right h (hw j hj))
        · exact (saving i hi j hj t ht).trans (mul_le_mul_of_nonneg_left h hn)
      _ = ((third i j).card : ℝ) * ((e*w i)*w j) := by simp
      _ ≤ (D : ℝ) * ((e*w i)*w j) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hn (hw j hj))
        exact_mod_cast degreeBound i hi j hj
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, D*e*w i*w j :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pair i hi j hj
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

end LocusCompression
