import Mathlib

namespace CarrierWitness

/-- Three tagged joins of equal speed on an ordered triple of time layers have
the same direction. This excludes every external double hit in the real control. -/
theorem equal_speed_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ = ‖w‖) (hv : ‖v‖ = ‖w‖)
    (join : a • u + b • v = (a+b) • w) : u = v := by
  have hs := congrArg (fun x : E => ‖x‖^2) join
  change ‖a • u + b • v‖^2 = ‖(a+b) • w‖^2 at hs
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right] at hs
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb,
    abs_of_pos (add_pos ha hb), hu, hv] at hs
  have hz : (a*b)*‖u-v‖^2 = 0 := by
    rw [norm_sub_sq_real, hu, hv]
    linear_combination -hs
  have h := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha.ne' hb.ne')
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

/-- From any original family remove every carrier certified by a rich curve.
The same remaining family simultaneously satisfies the light bound for every
witness, including witnesses chosen after the deletion. -/
theorem simultaneous_core {L ι : Type*} [DecidableEq L] (E : Finset L)
    (hit : ι → Finset L) (rich : Finset ι) (B K : ℕ)
    (richBudget : (rich.biUnion hit).card ≤ B)
    (lightBudget : ∀ i, i ∉ rich → (hit i).card ≤ K) :
    ∃ S ⊆ E, E.card ≤ S.card+B ∧
      (∀ i ∈ rich, Disjoint S (hit i)) ∧ (∀ i, (S ∩ hit i).card ≤ K) := by
  classical
  let R := rich.biUnion hit
  refine ⟨E \ R, Finset.sdiff_subset, ?_, ?_, ?_⟩
  · have he : E ⊆ (E \ R) ∪ R := by
      intro x hx
      by_cases h : x ∈ R <;> simp [hx,h]
    exact (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left richBudget _))
  · intro i hi
    exact Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨i,hi,hy⟩)
  · intro i
    by_cases hi : i ∈ rich
    · have hz : (E \ R) ∩ hit i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_biUnion.mpr ⟨i,hi,h₂⟩)
      simp [hz]
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (lightBudget i hi)

open MvPolynomial

/-- At a common anchor base point, a smooth vanishing factor of a three-factor
determinant must be accompanied by another vanishing factor. -/
theorem shared_mark_second_factor (p : Fin 3 → ℝ)
    (A B C D Q R S : MvPolynomial (Fin 3) ℝ)
    (baseA : eval p A=0) (baseB : eval p B=0)
    (baseC : eval p C=0) (baseD : eval p D=0)
    (fact : A*D-B*C=Q*R*S) (zeroQ : eval p Q=0)
    (smoothQ : ∃ i, eval p (pderiv i Q) ≠ 0) :
    eval p R=0 ∨ eval p S=0 := by
  obtain ⟨i,hi⟩ := smoothQ
  have h := congrArg (fun f : MvPolynomial (Fin 3) ℝ => eval p (pderiv i f)) fact
  change eval p (pderiv i (A*D-B*C)) = eval p (pderiv i (Q*R*S)) at h
  simpa [map_sub, pderiv_mul, baseA, baseB, baseC, baseD, zeroQ, hi,
    mul_eq_zero, eq_comm, or_comm, or_left_comm, or_assoc] using h

end CarrierWitness
