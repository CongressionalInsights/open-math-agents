import Oblique

/-!
# Picking regular points while retaining a fixed fraction of the records
-/

namespace OrchardRoots.Web
open Motion Finset MvPolynomial
open scoped Classical
noncomputable section

-- Degree decrease adapted from @julianibarz, Erdos101.erdos_101.R1.H2, p483.
private lemma drops {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := by
  have hstep (m : Fin 2 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv i F).support) :
      m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    have hm' := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hm'
    have hmF : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (fun hzero => hm' (by rw [hzero, zero_mul]))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    exact hsum ▸ MvPolynomial.le_totalDegree hmF
  obtain ⟨m, hm⟩ : (MvPolynomial.pderiv i F).support.Nonempty := by simpa using h
  have hpos := hstep m hm
  have hd : (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro n hn
    have hbound := hstep n hn
    omega
  omega

lemma has_partial {F : Curve} {p : P} (ne : F ≠ 0) (h : value F p = 0) :
    ∃ i : Fin 2, pderiv i F ≠ 0 := by
  by_contra! no
  have c : F = C (coeff 0 F) := by
    ext m
    rw [coeff_C]
    split
    · next e => rw [e]
    next e =>
      obtain ⟨i,hi⟩ : ∃ i, 1 ≤ m i := by
        by_contra! hm
        apply e
        ext i
        have := hm i
        simp
        omega
      let n := m - Finsupp.single i 1
      have mn : n + Finsupp.single i 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      have f := coeff_pderiv (i := i) F n
      rw [no,coeff_zero,mn] at f
      exact (mul_eq_zero.mp f.symm).resolve_right (by positivity)
  unfold value at h
  rw [c,eval_C] at h
  exact ne (c.trans (by rw [h,map_zero]))

theorem regularize {α : Type*} (f : α → P) (d : ℕ) {F : Curve} {S : Finset α}
    (ne : F ≠ 0) (deg : F.totalDegree ≤ d) (h : ∀ a ∈ S, value F (f a) = 0) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ ∃ T ⊆ S, S.card ≤ 2^d*T.card ∧
      ∀ a ∈ T, Regular G (f a) := by
  induction d generalizing F S with
  | zero =>
    refine ⟨F,deg,S,Subset.rfl,by simp,?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := has_partial ne (h a ha)
    have := drops i hi
    omega
  | succ d ih =>
    let T := S.filter fun a => Regular F (f a)
    by_cases enough : S.card ≤ 2*T.card
    · have one : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
      refine ⟨F,deg,T,filter_subset ..,enough.trans (Nat.mul_le_mul_right _ ?_),
        fun a ha => (mem_filter.mp ha).2⟩
      rw [pow_succ]
      omega
    let U := S.filter fun a => ¬Regular F (f a)
    have ut : T.card + U.card = S.card := card_filter_add_card_filter_not _
    have us : U ⊆ S := filter_subset ..
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨i,hi⟩ := has_partial ne (h a (us ha))
    have lo := drops i hi
    obtain ⟨G,hg,V,vs,vb,hv⟩ := ih hi (S := U) (by omega) (by
      intro b hb
      have r : (mark F (f b)).2 = 0 := by
        by_contra w
        exact (mem_filter.mp hb).2 ⟨h b (us hb),w⟩
      have g := Prod.mk_eq_zero.mp r
      fin_cases i
      · exact g.1
      exact g.2)
    refine ⟨G,by omega,V,vs.trans us,?_,hv⟩
    rw [pow_succ,mul_comm _ 2,mul_assoc]
    omega

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.regularize
