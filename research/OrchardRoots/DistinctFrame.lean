import LocalMotion

/-!
# Many prescribed columns with distinct original pivots on each surviving row
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

variable {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P} {y : I → P}
  {s : I → ι → ℝ} {K n r : ℕ}

lemma fresh (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (big : 2*K*r ≤ n) (Y : (ι → P) → Fin r → P) :
    ∃ b : ι → P, ∃ p : (ι → P) → P, ∃ T ⊆ S, n^2 ≤ (2*K)^2*T.card ∧
      ∀ a ∈ T, (∃ c ∈ S, x c = x a ∧ z c = b ∧ y c = p (x a)) ∧
        p (x a) ∉ univ.image (Y (x a)) := by
  let keep := fun a => y a ∉ univ.image (Y (x a))
  let R := S.filter keep
  have rs : R ⊆ S := filter_subset ..
  have many : n^2 ≤ 2*K*R.card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ big
    apply Nat.mul_le_mul_left
    apply le_trans _ (show (univ.image (Y w)).card ≤ r by
      simpa using card_image_le (s := univ) (f := Y w))
    refine card_le_card_of_injOn y ?_
      ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
    intro a ha
    obtain ⟨h,e⟩ := mem_filter.mp ha
    rw [← (row_mem.mp h).2]
    exact not_not.mp e
  obtain ⟨b,_,T,tr,dt,hb⟩ := many_neighbors x z (dense_nonempty hn many)
    (((o.sub rs).xn i).trans an) (((o.sub rs).zn i).trans an) (o.sub rs).pair
  have get (w : ι → P) (h : ∃ a ∈ T, x a = w) :
      ∃ p : P, ∃ c ∈ R, x c = w ∧ z c = b ∧ y c = p := by
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨c,hc,xc,zc⟩ := hb a ha
    exact ⟨y c,c,hc,xc,zc,rfl⟩
  choose! p hp using get
  refine ⟨b,p,T,tr.trans rs,kept_size hn many dt,?_⟩
  intro a ha
  obtain ⟨c,hc,xc,zc,yc⟩ := hp (x a) ⟨a,ha,rfl⟩
  refine ⟨⟨c,rs hc,xc,zc,yc⟩,?_⟩
  rw [← xc,← show y c = p (x c) by rw [xc,yc]]
  exact (mem_filter.mp hc).2

lemma img_push {Y : Fin r → P} {p : P} :
    univ.image (push p Y) = insert p (univ.image Y) := by
  ext a
  simp only [mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨j,(push_tail p Y j).symm⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨j.succ,push_tail p Y j⟩

theorem many_distinct (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (G : Curve) (reg : ∀ a ∈ S, Regular G (y a))
    (r : ℕ) (big : 2*price K r*r ≤ n) :
    ∃ (b : Fin r → ι → P) (Y : (ι → P) → Fin r → P), ∃ T ⊆ S, n^2 ≤ price K r*T.card ∧
      ∀ a ∈ T, Frame G b (x a) (Y (x a)) ∧
        univ.image (Y (x a)) ⊆ A ∧ (univ.image (Y (x a))).card = r := by
  induction r with
  | zero =>
    exact ⟨0,0,S,Subset.rfl,dense,fun a _ => ⟨fun j => Fin.elim0 j,by simp⟩⟩
  | succ r ih =>
    have big' : 2*price K r*r ≤ n :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (price_up K r)) (Nat.le_succ r)).trans big
    obtain ⟨b,Y,T,ts,dt,h⟩ := ih big'
    obtain ⟨c,p,U,ut,du,u⟩ := fresh (o.sub ts) i an hn dt big' Y
    refine ⟨push c b,fun w => push (p w) (Y w),U,ut.trans ts,du,?_⟩
    intro a ha
    obtain ⟨fr,sub,size⟩ := h a (ut ha)
    obtain ⟨⟨e,he,ex,ez,ey⟩,de⟩ := u a ha
    refine ⟨?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        simp only [push_head,← ex,← ez]
        rw [show p (x e) = y e by rw [ex,ey]]
        exact ⟨reg e (ts he),_,o.cell e (ts he)⟩
      | succ j =>
        simp only [push_tail]
        exact fr j
    rw [img_push,card_insert_of_notMem de,size]
    exact ⟨insert_subset (ey ▸ o.my e (ts he)) sub,rfl⟩

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.many_distinct
