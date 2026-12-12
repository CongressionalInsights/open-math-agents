import LinkEnergy
import HighCubic

/-!
# Two guides suffice for high energy, with arbitrary pivots
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


variable {A : Finset P} {k C d : ℕ} {L : Latin} {F : Curve}

lemma bad_guided {L : Latin} {T : Finset Triple} {H : Curve}
    (cap : Capped A k) (mem : Belongs A L) (col : straight L)
    (sub : T ⊆ L.T) (good : ∀ a ∈ T, Regular F a.1 ∧ Regular H a.2.2)
    (bad : ∀ a ∈ T, ¬proper F (X 0) H a) : T.card ≤ 6*k*A.card := by
  let N := A.card*(2*k)
  have rt : 6*k*A.card = N+(N+N) := by unfold N;ring
  rw [rt]
  apply two_cases (fun a => badSlope (mark F a.1) (mark (X 0) a.2.1))
  · intro S st fail
    refine bad_pairs cap Prod.fst (fun t => t.2.1) ?_ (fun _ ha => (good _ (st ha)).1) fail ?_
    · intro a ha
      have m := mem (sub (st ha))
      exact ⟨m.1,m.2.1⟩
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change p=p' at e
    change q=q' at h
    subst p' q'
    rw [L.xy _ _ _ _ (sub (st ha)) (sub (st hb))]
  intro S st ok
  apply two_cases (fun a => badSlope (mark (X 0) a.2.1) (mark H a.2.2))
  · intro U us fail
    refine (count_groups (S := U) (fun t => t.2.1) A.card k ?_ ?_).trans
      (Nat.mul_le_mul_left _ (by omega))
    · exact card_le_card (image_subset_iff.mpr fun _ h => (mem (sub (st (us h)))).2.1)
    intro a _ V vu e
    refine (card_le_card_of_injOn (fun t : Triple => t.2.2) ?_ ?_).trans
      (Spatial.vertical_bound cap a.2.1.1)
    · intro u hu
      refine mem_filter.mpr ⟨(mem (sub (st (us (vu hu))))).2.2,?_⟩
      rw [← e u hu]
      rcases fail u (vu hu) with g|g
      · exact g.symm
      simp only [pitch,mark,value,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        map_one,map_zero,one_mul,zero_mul,add_zero] at g
      exact sub_eq_zero.mp g
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb g
    have h : q=q' := (e _ ha).trans (e _ hb).symm
    change r=r' at g
    subst q' r'
    rw [L.yz _ _ _ _ (sub (st (us (vu ha)))) (sub (st (us (vu hb))))]
  intro U us ok'
  refine bad_pairs (F := H) (G := F) cap (fun t => t.2.2) Prod.fst ?_
    (fun _ h => (good _ (st (us h))).2) ?_ ?_
  · intro a ha
    have m := mem (sub (st (us ha)))
    exact ⟨m.2.2,m.1⟩
  · intro a ha
    by_contra c
    exact bad a (st (us ha)) (oblique (col (sub (st (us ha)))) (ok a (us ha)) (ok' a ha) c)
  rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
  change r=r' at e
  change p=p' at h
  subst r' p'
  rw [L.xz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]

def restrictTable (L : Latin) (T : Finset Triple) (sub : T ⊆ L.T) : Latin where
  A := L.A
  B := L.B
  C := L.C
  T := T
  sub := sub.trans L.sub
  xy := fun _ _ _ _ h i => L.xy _ _ _ _ (sub h) (sub i)
  xz := fun _ _ _ _ h i => L.xz _ _ _ _ (sub h) (sub i)
  yz := fun _ _ _ _ h i => L.yz _ _ _ _ (sub h) (sub i)

lemma restrict_cubes {S : Finset Triple} (st : S ⊆ L.T) :
    (restrictTable L S st).cubes ⊆ L.cubes := by
  have hit {x z q b : P} (h : (restrictTable L S st).link x z q b) : L.link x z q b := by
    obtain ⟨r,m,g,j⟩ := h
    exact ⟨r,m,st g,st j⟩
  intro u hu
  obtain ⟨m,⟨a,b⟩,c,e⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨m,⟨hit a,hit b⟩,hit c,hit e⟩

lemma thin_bad {S : Finset Triple} {H : Curve}
    (h : Energy.Planar A k L) (st : S ⊆ L.T)
    (reg : ∀ a ∈ S, Regular F a.1 ∧ Regular H a.2.2)
    (mass : A.card^2 ≤ C*S.card) (big : 2*C*(6*k) ≤ A.card) :
    A.card^2 ≤ 2*C*(S.filter (proper F (X 0) H)).card := by
  let T := S.filter fun a => ¬ proper F (X 0) H a
  have cost : T.card ≤ 6*k*A.card :=
    bad_guided (capped_of_green h.cap) (valid_all h) (valid_lines h)
      ((filter_subset ..).trans st) (fun _ e => reg _ (mem_filter.mp e).1)
      (fun _ e => (mem_filter.mp e).2)
  have le : 2*C*T.card ≤ A.card^2 := calc
    _ ≤ 2*C*(6*k*A.card) := Nat.mul_le_mul_left _ cost
    _ ≤ _ := by rw [← mul_assoc,sq];exact Nat.mul_le_mul_right _ big
  rw [← card_filter_add_card_filter_not (proper F (X 0) H),mul_add] at mass
  rw [mul_assoc] at le ⊢
  unfold T at le
  omega

theorem guided_cubes (k d C : ℕ) : ∃ R N : ℕ, 0 < R ∧
    ∀ {A : Finset P} {L : Latin} {S : Finset Triple} {F H : Curve}, N ≤ A.card →
      Energy.Planar A k L → S ⊆ L.T → A.card^2 ≤ C*S.card →
      F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, Regular F a.1 ∧ Regular H a.2.2) →
      A.card^5 ≤ R * L.cubes.card := by
  obtain ⟨m,link⟩ := from_joins d
  obtain ⟨R,N,rp,enough⟩ := linked_cubes k m (2*C)
  refine ⟨R,max N (2*C*(6*k)),rp,?_⟩
  intro A L S F H big planar st mass df dh reg
  let T := S.filter (proper F (X 0) H)
  have sub : T ⊆ S := filter_subset ..
  have ts := sub.trans st
  have many : A.card^2 ≤ 2*C*T.card :=
    thin_bad planar st reg mass ((le_max_right ..).trans big)
  have labels : Linked (restrictTable L T ts) m :=
    link df dh (fun _ g => ⟨(reg _ (sub g)).1.1,(reg _ (sub g)).2.1,(mem_filter.mp g).2⟩)
  exact (enough (L := restrictTable L T ts) ((le_max_left ..).trans big) le_rfl (capped_of_green planar.cap) planar.rows
    (card_le_card planar.cols) (card_le_card planar.out) labels many).trans
    (Nat.mul_le_mul_left _ (card_le_card (restrict_cubes ts)))

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.guided_cubes
