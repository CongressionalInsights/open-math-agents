import Specified
import RichBases

/-!
# Regular curves for all eight positions, on the same family
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

theorem first_local {k : ℕ} (hk : 0 < k) :
  ∀ C : ℕ, 0 < C → ∃ D B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin}
    {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L →
    (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
    ∃ F : Curve, F.totalDegree ≤ D ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
      ∀ a ∈ T, Regular F a.p := by
  intro C cp
  obtain ⟨E,M,ep,bases⟩ := rich_bases k (k+2) C cp
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨D,B,N,bp,finish⟩ := specified_endpoint (Fin (k+3)) k E i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk ep (by simp)
  refine ⟨D,B*(2*C),max M N,by positivity,?_⟩
  intro A L S big planar g mass
  obtain ⟨R,F,hF,dR,p,rich⟩ := bases ((le_max_left ..).trans big) planar g mass
  obtain ⟨x,z,y,s,o,base⟩ := aligned_table planar p hF
  obtain ⟨G,gd,U,ur,dU,reg⟩ := finish ((le_max_right ..).trans big) le_rfl
    (capped_of_green planar.cap) o dR
  exact ⟨G,gd,S.filter fun a => a.base ∈ U,filter_subset ..,
    lift_bases (fun _ ht => rich _ (ur ht)) dU,fun a ha => by
      have e := reg a.base (mem_filter.mp ha).2
      change Regular G (x a.base 0) at e
      rw [base] at e
      exact e⟩

theorem local_face {k : ℕ} (hk : 0 < k) (I : Finset (Fin 8)) :
    ∀ C : ℕ, 0 < C → ∃ D B N : ℕ, 0 < B ∧ ∀ {A : Finset P} {L : Latin}
      {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L →
      (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ F : Curves, (∀ i, (F i).totalDegree ≤ D) ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
        ∀ a ∈ T, ∀ i ∈ I, Regular (F i) (a.point i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C cp
    refine ⟨0,C,0,cp,?_⟩
    intro A L S _ _ _ big
    exact ⟨fun _ => 0,by simp,S,Subset.rfl,big,by simp⟩
  | @insert i I ni ih =>
    intro C cp
    obtain ⟨d,b,n,bp,step⟩ := ih C cp
    obtain ⟨D,B,N,Bp,more⟩ := first_local hk b bp
    refine ⟨max d D,B,max n N,Bp,?_⟩
    intro A L S hn g good big
    obtain ⟨F,fd,T,ts,tb,reg⟩ := step ((le_max_left ..).trans hn) g good big
    obtain ⟨M,f,gm,inj,ok,eq⟩ := rotate g i
    have sub : ∀ a ∈ T.image f, Fits M a := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ok _ (good _ (ts ha))
    rw [← card_image_of_injective T inj] at tb
    obtain ⟨G,gd,V,vt,vb,vreg⟩ := more ((le_max_right ..).trans hn) gm sub tb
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


end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.local_face
