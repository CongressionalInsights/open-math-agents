import CubicFaces

/-!
# Getting rid of vertical lines and tangencies
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section


def Regular (F : Curve) (p : P) := value F p = 0 ∧ (mark F p).2 ≠ 0

def badSlope (p q : Mark ℝ) := p.1.1 = q.1.1 ∨ pitch p p q = 0

lemma oblique {p q r : Mark ℝ} (h : area p q r = 0)
    (a : ¬badSlope p q) (b : ¬badSlope q r) (c : ¬badSlope r p) : Join p q r := by
  obtain ⟨pq,l⟩ := not_or.mp a
  obtain ⟨qr,m⟩ := not_or.mp b
  obtain ⟨rp,n⟩ := not_or.mp c
  let u := (p.1.2-q.1.2)/(p.1.1-q.1.1)
  let v := q.1.2-u*q.1.1
  have cp : cut u v p := by
    unfold cut v u
    have := sub_ne_zero.mpr pq
    field_simp
    ring
  have cq : cut u v q := by unfold cut v; ring
  have cr : cut u v r := by
    unfold cut v u
    have := sub_ne_zero.mpr pq
    unfold area at h
    field_simp
    linear_combination h
  refine ⟨h,pq,Ne.symm rp,qr,?_,?_,?_⟩
  · rw [pitch_eq _ cq cr]
    exact mul_ne_zero (normal_ne l cp cq) (sub_ne_zero.mpr (Ne.symm qr))
  · rw [pitch_eq _ cp cr]
    exact mul_ne_zero (normal_ne m cq cr) (sub_ne_zero.mpr rp)
  rw [pitch_eq _ cq cp]
  exact mul_ne_zero (normal_ne n cr cp) (sub_ne_zero.mpr pq)

variable {A : Finset P} {k : ℕ} {F G : Curve}

lemma tangent_bound (cap : Capped A k) (p : P) (g : Regular F p) :
    (A.filter fun q => pitch (mark F p) (mark F p) (mark G q) = 0).card ≤ k := by
  let n := (mark F p).2
  apply cap _ (filter_subset ..) p (-n.2,n.1)
  intro q h
  have e : n.1*(q.1-p.1)+n.2*(q.2-p.2)=0 := (mem_filter.mp h).2
  by_cases b : n.1 = 0
  · have c : n.2 ≠ 0 := fun z => g.2 (Prod.ext b z)
    rw [b,zero_mul,zero_add] at e
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left c)
    refine ⟨(p.1-q.1)/n.2,Prod.ext ?_ ?_⟩
    · change q.1 = p.1 + (p.1-q.1)/n.2*(-n.2)
      field_simp
      ring
    change q.2 = p.2 + (p.1-q.1)/n.2*n.1
    rw [b,mul_zero,add_zero,eq]
  refine ⟨(q.2-p.2)/n.1,Prod.ext ?_ ?_⟩
  · change q.1 = p.1 + (q.2-p.2)/n.1*(-n.2)
    field_simp
    linear_combination e
  change q.2 = p.2 + (q.2-p.2)/n.1*n.1
  rw [div_mul_cancel₀ _ b]
  ring

lemma slope_bound (cap : Capped A k) (p : P) (g : Regular F p) :
    (A.filter fun q => badSlope (mark F p) (mark G q)).card ≤ 2*k := by
  have sub : (A.filter fun q => badSlope (mark F p) (mark G q)) ⊆
      (A.filter fun q => q.1 = p.1) ∪
      (A.filter fun q => pitch (mark F p) (mark F p) (mark G q) = 0) := by
    intro q h
    obtain ⟨m,e⟩ := mem_filter.mp h
    rcases e with a|b
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,a.symm⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,b⟩))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (Spatial.vertical_bound cap _) (tangent_bound cap p g)))

lemma bad_pairs {I : Type} {S : Finset I} (cap : Capped A k) (p q : I → P)
    (mem : ∀ a ∈ S, p a ∈ A ∧ q a ∈ A) (reg : ∀ a ∈ S, Regular F (p a))
    (bad : ∀ a ∈ S, badSlope (mark F (p a)) (mark G (q a)))
    (unique : ∀ a ∈ S, ∀ c ∈ S, p a = p c → q a = q c → a = c) :
    S.card ≤ A.card*(2*k) := by
  apply count_groups p
  · exact card_le_card (image_subset_iff.mpr fun _ ha => (mem _ ha).1)
  intro b hb T ts e
  apply (card_le_card_of_injOn q ?_ ?_).trans (slope_bound (G := G) cap _ (reg b hb))
  · intro a ha
    apply mem_filter.mpr
    exact ⟨(mem _ (ts ha)).2,by rw [← e _ ha]; exact bad _ (ts ha)⟩
  intro a ha c hc eq
  exact unique a (ts ha) c (ts hc) ((e _ ha).trans (e _ hc).symm) eq

def proper (F G H : Curve) (t : Triple) :=
  Join (mark F t.1) (mark G t.2.1) (mark H t.2.2)

def straight (L : Latin) :=
  ∀ ⦃p q r : P⦄, (p,q,r) ∈ L.T → wedge (p-q) (r-q) = 0

lemma bad_triples {L : Latin} {T : Finset Triple} {H : Curve}
    (cap : Capped A k) (mem : Belongs A L) (col : straight L)
    (sub : T ⊆ L.T) (good : ∀ a ∈ T, Regular F a.1 ∧ Regular G a.2.1 ∧ Regular H a.2.2)
    (bad : ∀ a ∈ T, ¬proper F G H a) : T.card ≤ 6*k*A.card := by
  let N := A.card*(2*k)
  have rt : 6*k*A.card = N+(N+N) := by unfold N;ring
  rw [rt]
  apply two_cases (fun a => badSlope (mark F a.1) (mark G a.2.1))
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
  apply two_cases (fun a => badSlope (mark G a.2.1) (mark H a.2.2))
  · intro U us fail
    refine bad_pairs cap (fun t => t.2.1) (fun t => t.2.2)
      (fun _ h => (mem (sub (st (us h)))).2) (fun _ h => (good _ (st (us h))).2.1) fail ?_
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change q=q' at e
    change r=r' at h
    subst q' r'
    rw [L.yz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]
  intro U us ok'
  refine bad_pairs (F := H) (G := F) cap (fun t => t.2.2) Prod.fst ?_
    (fun _ h => (good _ (st (us h))).2.2) ?_ ?_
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

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.bad_triples
