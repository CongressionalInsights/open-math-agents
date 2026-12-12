import RareFace

/-!
# One cubic through all three points of many original records
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

theorem few_selected {k : ℕ} (hk : 0 < k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram} {B : Finset Triple},
      N ≤ A.card → Energy.Planar A k L → (∀ a ∈ S, Fits L a) → (∀ a ∈ S, a.base ∈ B) →
      Rare B A.card K → C*S.card < A.card^5 := by
  obtain ⟨D,B,n,_,extract⟩ := local_face hk univ C cp
  obtain ⟨K,N,kp,sparse⟩ := few_regular D k B
  refine ⟨K,max n N,kp,?_⟩
  intro A L S T hn g good sub av
  by_contra! big
  obtain ⟨F,fd,U,us,ub,reg⟩ := extract ((le_max_left ..).trans hn) g good big
  exact ub.not_gt (sparse ((le_max_right ..).trans hn) (valid_all g)
    (capped_of_green g.cap) (valid_lines g) fd (fun _ ha => good _ (us ha))
    (fun _ ha i => reg _ ha i (mem_univ i)) (fun _ ha => sub _ (us ha)) av)

theorem few_cubes {k : ℕ} (hk : 0 < k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin},
      N ≤ A.card → Energy.Planar A k L → Rare L.T A.card K → C*L.cubes.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := few_selected hk C cp
  refine ⟨K,N,kp,?_⟩
  intro A L hn g av
  obtain ⟨U,l,fit⟩ := diagrams_of_cubes L
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ l)
    (few hn g fit (fun _ ha => (fit _ ha).near₀) av)

def Holds (S : Finset Triple) (n : ℕ) (c : ℝ) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ c*(n:ℝ)^2 ≤ (S.filter (full F)).card

lemma holds_of_fail {S : Finset Triple} {n K : ℕ} (kp : 0 < K) (fail : ¬ Rare S n K) :
    Holds S n (K:ℝ)⁻¹ := by
  unfold Rare at fail
  push Not at fail
  obtain ⟨G,nz,small,many⟩ := fail
  have pos : 0 < (K:ℝ) := by exact_mod_cast kp
  exact ⟨G,nz,small,(inv_mul_le_iff₀ pos).mpr (by exact_mod_cast many.le)⟩

lemma restrict_planar {A : Finset P} {L : Latin} {k : ℕ} (g : Energy.Planar A k L)
    {S : Finset Triple} (sub : S ⊆ L.T) : Energy.Planar A k (restrictTable L S sub) :=
  ⟨g.cap,g.rows,g.cols,g.out,g.one,g.two,g.three,fun t ht => g.col t (sub ht)⟩

/-- The cubic has all three marks on a positive density of the specified triples.
No conditions are imposed on the middle marks in advance. -/
theorem same_triples (k d : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {A : Finset P} {L : Latin}
      {S : Finset Triple} {F H : Curve},
      N ≤ A.card → Energy.Planar A k L → S ⊆ L.T → δ*(A.card:ℝ)^2 ≤ S.card →
      F ≠ 0 → H ≠ 0 → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, value F a.1 = 0 ∧ value H a.2.2 = 0) → Holds S A.card c := by
  obtain ⟨C,_,cost⟩ := reciprocal_budget δ hd
  obtain ⟨R,M,rp,force⟩ := curve_cubes k d C
  obtain ⟨K,N,kp,few⟩ := few_cubes hk R rp
  refine ⟨(K:ℝ)⁻¹,by positivity,max M N,?_⟩
  intro A L S F H big planar sub mass f h df dh vanish
  have good := restrict_planar planar sub
  exact holds_of_fail kp fun av =>
    (few ((le_max_right ..).trans big) good av).not_ge
      (force ((le_max_left ..).trans big) good (S := S) Subset.rfl (cost _ _ mass)
        f h df dh vanish)
end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.few_selected
#print axioms OrchardRoots.Local.few_cubes
#print axioms OrchardRoots.Local.same_triples
