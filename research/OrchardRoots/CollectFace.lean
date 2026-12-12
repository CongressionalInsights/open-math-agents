import Rotations

/-!
# From one repeatable endpoint estimate to a whole cubic
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

def First (k : ℕ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {A : Finset P} {L : Latin}
    {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
    (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
    ∃ F : Curve, F.totalDegree ≤ D ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
      ∀ a ∈ T, Regular F a.p

lemma weaken {A : Finset P} {n K K' d : ℕ} (h : avoids A n K d) (e : K' ≤ K) :
    avoids A n K' d :=
  fun f f0 fd => (Nat.mul_le_mul_right _ e).trans (h f f0 fd)

lemma collect {k : ℕ} (h : First k) (I : Finset (Fin 8)) :
    ∀ C : ℕ, 0 < C → ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {A : Finset P} {L : Latin}
      {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ F : Curves, (∀ i, (F i).totalDegree ≤ D) ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
        ∀ a ∈ T, ∀ i ∈ I, Regular (F i) (a.point i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C cp
    refine ⟨0,C,1,0,cp,by decide,?_⟩
    intro A L S _ _ _ _ big
    exact ⟨fun _ => 0,by simp,S,Subset.rfl,big,by simp⟩
  | @insert i I ni ih =>
    intro C cp
    obtain ⟨d,b,k₀,n,bp,kp,step⟩ := ih C cp
    obtain ⟨D,B,K,N,Bp,_,more⟩ := h b bp
    refine ⟨max d D,B,max k₀ K,max n N,Bp,kp.trans_le (le_max_left ..),?_⟩
    intro A L S hn g av good big
    obtain ⟨F,fd,T,ts,tb,reg⟩ := step ((le_max_left ..).trans hn) g
      (weaken av (le_max_left ..)) good big
    obtain ⟨M,f,gm,inj,ok,eq⟩ := rotate g i
    have sub : ∀ a ∈ T.image f, Fits M a := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ok _ (good _ (ts ha))
    rw [← card_image_of_injective T inj] at tb
    obtain ⟨G,gd,V,vt,vb,vreg⟩ := more ((le_max_right ..).trans hn) gm
      (weaken av (le_max_right ..)) sub tb
    let U := T.filter fun a => f a ∈ V
    have ut : U ⊆ T := filter_subset ..
    have vu : V ⊆ U.image f := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (vt ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,ha⟩)
    refine ⟨Function.update F i G,?_,U,ut.trans ts,
      vb.trans (Nat.mul_le_mul_left _ ((card_le_card vu).trans card_image_le)),?_⟩
    · intro j
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact gd.trans (le_max_right ..)
      rw [Function.update_of_ne e]
      exact (fd j).trans (le_max_left ..)
    intro a ha j hj
    rcases mem_insert.mp hj with e|l
    · rw [e,Function.update_self,← eq]
      exact vreg _ (mem_filter.mp ha).2
    rw [Function.update_of_ne (show j ≠ i from by
      intro e
      subst j
      exact ni l)]
    exact reg _ (ut ha) _ l

theorem cubes_sparse {k : ℕ} (h : First k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      (∀ a ∈ S, Fits L a) → C*S.card < A.card^5 := by
  obtain ⟨D,B,k₀,n,_,kp,extract⟩ := collect h univ C cp
  obtain ⟨K,N,_,sparse⟩ := sparse_regular D k B
  refine ⟨max k₀ K,max n N,kp.trans_le (le_max_left ..),?_⟩
  intro A L S hn g av good
  by_contra! big
  obtain ⟨F,fd,T,ts,tb,reg⟩ := extract ((le_max_left ..).trans hn) g
    (weaken av (le_max_left ..)) good big
  exact tb.not_gt (sparse ((le_max_right ..).trans hn) (valid_all g)
    (capped_of_green g.cap) (valid_lines g) fd (fun _ ha => good _ (ts ha))
    (fun _ ha i => reg _ ha i (mem_univ i)) (weaken av (le_max_right ..)))

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.collect
#print axioms OrchardRoots.Web.cubes_sparse
