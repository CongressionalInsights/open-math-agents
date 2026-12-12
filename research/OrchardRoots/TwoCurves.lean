import TwoGuides

/-!
# A cubic from two bounded-degree curves and arbitrary pivots
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


set_option maxHeartbeats 600000 in
theorem curve_cubes (k d C : ℕ) : ∃ R N : ℕ, 0 < R ∧
    ∀ {A : Finset P} {L : Latin} {S : Finset Triple} {F H : Curve}, N ≤ A.card →
      Energy.Planar A k L → S ⊆ L.T → A.card^2 ≤ C*S.card →
      F ≠ 0 → H ≠ 0 → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, value F a.1 = 0 ∧ value H a.2.2 = 0) →
      A.card^5 ≤ R * L.cubes.card := by
  obtain ⟨R,N,rp,good⟩ := guided_cubes k d (C*2^d*2^d)
  refine ⟨R,N,rp,?_⟩
  intro A L S F H big planar sub mass f h df dh vanish
  obtain ⟨f',e,T,ts,a,reg⟩ := regularize (fun t : Triple => t.1) d f df
    (S := S) (fun _ g => (vanish _ g).1)
  obtain ⟨h',j,U,ut,b,rr⟩ := regularize (fun t : Triple => t.2.2) d h dh
    (S := T) (fun _ g => (vanish _ (ts g)).2)
  refine good (S := U) (F := f') (H := h') big planar (ut.trans (ts.trans sub)) ?_ e j (fun _ g => ⟨reg _ (ut g),rr _ g⟩)
  rw [mul_assoc,mul_assoc]
  exact mass.trans (Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_left _ b)))

lemma capture_of_failure {A : Finset P} {K : ℕ} (kp : 0 < K)
    (h : ¬ avoids A A.card K 3) :
    ∃ T ⊆ A, (K:ℝ)⁻¹ * A.card ≤ T.card ∧ Green69.OnCubic T := by
  have pos : 0 < (K:ℝ) := by exact_mod_cast kp
  unfold avoids at h
  push Not at h
  obtain ⟨F,nf,fd,e⟩ := h
  exact ⟨A.filter fun p => value F p = 0,filter_subset ..,
    (inv_mul_le_iff₀ pos).mpr (by exact_mod_cast e.le),F,nf,fd,fun _ m => (mem_filter.mp m).2⟩

lemma no_guides (k d C : ℕ) (hk : 0 < k) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Triple} {F H : Curve},
      N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      S ⊆ L.T → A.card^2 ≤ C*S.card → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, Regular F a.1 ∧ Regular H a.2.2) → False := by
  obtain ⟨R,M,rp,force⟩ := guided_cubes k d C
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) R rp
  refine ⟨K,max M N,kp,?_⟩
  intro A L S F H big planar av sub mass df dh reg
  obtain ⟨U,l,fit⟩ := diagrams_of_cubes L
  exact (few ((le_max_right ..).trans big) planar av fit).not_ge
    ((force ((le_max_left ..).trans big) planar sub mass df dh reg).trans (Nat.mul_le_mul_left _ l))

/-- Neither the meeting points nor the other points of the ambient set
need to lie on any prescribed curves. The hypothesis on the two endpoints
is imposed on the very same positive-density subset of the records. -/
theorem two_curves (k d : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {A : Finset P} {L : Latin}
      {S : Finset Triple} {F H : Curve},
      N ≤ A.card → Energy.Planar A k L → S ⊆ L.T → δ*(A.card:ℝ)^2 ≤ S.card →
      F ≠ 0 → H ≠ 0 → F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, value F a.1 = 0 ∧ value H a.2.2 = 0) →
      ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,_,cost⟩ := reciprocal_budget δ hd
  obtain ⟨R,M,rp,force⟩ := curve_cubes k d C
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) R rp
  refine ⟨(K:ℝ)⁻¹,by positivity,max M N,?_⟩
  intro A L S F H big planar sub mass f h df dh vanish
  apply capture_of_failure kp
  intro av
  obtain ⟨U,l,fit⟩ := diagrams_of_cubes L
  exact (few ((le_max_right ..).trans big) planar av fit).not_ge
    ((force ((le_max_left ..).trans big) planar sub (cost _ _ mass) f h df dh vanish).trans
      (Nat.mul_le_mul_left _ l))

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.curve_cubes
#print axioms OrchardRoots.Cross.no_guides
#print axioms OrchardRoots.Cross.two_curves
