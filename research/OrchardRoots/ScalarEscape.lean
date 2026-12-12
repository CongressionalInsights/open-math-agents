import CornerCover

/-!
# Independent motion from unboundedly many scalar values

This is a one-coordinate version of the sample argument. We can
avoid an arbitrary bounded list of specified real numbers.
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

lemma scalar_escape {I : Type} (x : I → ℝ) (S : ℕ → Set I)
    (h : ∀ m, ∀ B : Finset ℝ, B.card ≤ m → ∃ i ∈ S m, x i ∉ B) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      ∃ H : Derivation Base Limit Limit, H (sample fun s => x (a s)) ≠ 0 := by
  let T (s : Tests) := s.filter fun F => 0 < F.totalDegree
  let B (s : Tests) := (T s).image fun F : Family => (coeff 0 F : ℕ → ℝ) (cost s)
  have b (s : Tests) : (B s).card ≤ cost s := by
    refine Finset.card_image_le.trans ?_
    calc
      _ = ∑ _ ∈ T s, 1 := by simp
      _ ≤ ∑ F ∈ T s, F.totalDegree := Finset.sum_le_sum fun _ e => (Finset.mem_filter.mp e).2
      _ ≤ cost s := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  choose a ha no using fun s => h (cost s) (B s) (b s)
  refine ⟨a,ha,?_⟩
  by_contra! stuck
  obtain ⟨f,hf⟩ := fixed_down stuck
  let p : Family := C f + X 0
  have pos : 0 < p.totalDegree := by
    have hit : Finsupp.single (0 : Fin 2) 1 ∈ p.support := by
      have e : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := Ne.symm (by simp)
      simp [mem_support_iff,p,coeff_X,coeff_C,e]
    have d := le_totalDegree hit
    change 1 ≤ p.totalDegree
    simpa using d
  obtain ⟨s,e,hp⟩ := ((Germ.coe_eq.mp hf).and (test p)).exists
  apply no s
  refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,pos⟩,?_⟩
  have v : coeff 0 p = f := by simp [p,coeff_X,coeff_C]
  rw [v]
  exact e

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.scalar_escape
