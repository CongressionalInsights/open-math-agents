import AlignedCapture

/-!
# Localizing avoidance to one endpoint slot and the pivot
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {ι I J : Type} {A : Finset P} {S : Finset I} {anchors : J → ι → P}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K k : ℕ}

lemma remove_first {J : Type} {d : ℕ} {anchors : J → ι → P}
    (o : Table A S x z y s) (an : A.card ≤ n) (i : ι)
    (dS : n^2 ≤ K*S.card) {X : Finset P} (av : avoids X n (4*K) d)
    (mx : ∀ a ∈ S, x a i ∈ X)
    (F : Curve) (nf : F ≠ 0) (sf : F.totalDegree ≤ d)
    (ch : ∀ w, stuck anchors i w → value F (w i) = 0) :
    ∃ T ⊆ S, n^2 ≤ (2*K)*T.card ∧ ∀ a ∈ T, ¬ stuck anchors i (x a) := by
  let keep := fun a => ¬ stuck anchors i (x a)
  refine ⟨S.filter keep,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  apply survive z keep ((o.zn i).trans an) dS
  intro w _
  have h (a : I) (ha : a ∈ (sectionAt S z w).filter (fun a => ¬ keep a)) :
      a ∈ S ∧ z a = w ∧ stuck anchors i (x a) := by
    obtain ⟨h,g⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,not_not.mp g⟩
  refine av.few (by omega) F nf sf (fun a => x a i) ?_
    (fun a ha => mx a (h a ha).1) (fun a ha => ch _ (h a ha).2.2)
  intro a ha b hb e
  obtain ⟨as',az,_⟩ := h a ha
  obtain ⟨bs,bz,_⟩ := h b hb
  exact o.pair a as' b bs (o.sameX a as' b bs i e) (az.trans bz.symm)

variable [Fintype ι]

lemma pivot_row (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι)
    {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) (w : ι → P) :
    ∃ r t : ι, r ≠ t ∧ ∃ f : ℝ, f ≠ 0 ∧
      2*K * ((sectionAt S x w).filter fun a => ¬ s a r = f * s a t).card ≤ n := by
  let T := sectionAt S x w
  have sub : T ⊆ S := fun _ h => (row_mem.mp h).1
  have same : ∀ a ∈ T, x a = w := fun _ h => (row_mem.mp h).2
  by_cases tiny : 2*K*T.card ≤ n
  · exact ⟨i,j,ij,1,one_ne_zero,(Nat.mul_le_mul_left _ (card_filter_le ..)).trans tiny⟩
  have piv : determines T y := by
    intro F hF vant
    by_contra nz
    exact tiny (av.few le_rfl F nz hF y (section_inj o w)
      (fun _ ha => my _ (sub ha)) vant)
  have ne : T.Nonempty := by
    by_contra! e
    simp [e] at tiny
  obtain ⟨a,ha⟩ := ne
  have hwa := same a ha
  have room : Room w := by
    rw [← hwa]
    exact room_of_cap cap m hk (o.cell a (sub ha)).distinct (o.mx a (sub ha))
  obtain ⟨r,t,rt,f,nf,Q,nq,qd,holds⟩ :=
    row_theorem ⟨a,ha⟩ room piv same (fun b hb => pre b (sub hb))
      (fun b hb => o.cell b (sub hb)) i j l ij il jl (hwa ▸ ok a (sub ha))
  refine ⟨r,t,rt,f,nf,?_⟩
  apply av.few le_rfl Q nq (qd.trans (by omega)) y
    ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
  · exact fun a ha => my a (sub (mem_filter.mp ha).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)


lemma pivot_rows (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι) (hn : 0 < n) (an : A.card ≤ n)
    (dense : n^2 ≤ K * S.card) {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ (2*K) * Fintype.card (ι × ι) * T.card ∧
      ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  choose r t rt f nf hit using pivot_row o cap hk m av my pre i j l ij il jl ok
  let keep := fun a => s a (r (x a)) = f (x a) * s a (t (x a))
  have ds : n^2 ≤ 2*K * (S.filter keep).card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ (hit w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨h,fail⟩ := mem_filter.mp ha
    have e : x a = w := (row_mem.mp h).2
    exact mem_filter.mpr ⟨h,by simpa only [keep,e] using fail⟩
  obtain ⟨⟨u,v⟩,T,ts,mass,h⟩ :=
    color (fun a => (r (x a),t (x a))) hn ds
  obtain ⟨a,ha⟩ := dense_nonempty hn mass
  have diff : u ≠ v := by
    have e := h a ha
    rw [← show r (x a) = u from congrArg Prod.fst e,← show t (x a) = v from congrArg Prod.snd e]
    exact rt _
  refine ⟨u,v,diff,T,ts.trans (filter_subset ..),mass,f,nf,?_⟩
  intro b hb
  obtain ⟨eu,ev⟩ := Prod.mk.inj (h b hb)
  rw [← eu,← ev]
  exact (mem_filter.mp (ts hb)).2

theorem local_ratio (ι : Type) [Fintype ι] (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (C : ℕ) (hc : 0 < C) :
    ∃ D L B : ℕ, 0 < L ∧ 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      0 < n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L D →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → n^2 ≤ C * S.card →
      ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧
        ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  obtain ⟨M,select⟩ := prepare ι
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  have pos := budget_pos M C hc
  have pc : 0 < Fintype.card ι := by omega
  refine ⟨max 6 d,4*budget M C,rowCost ι M C,by positivity,?_,?_⟩
  · rw [rowCost,Fintype.card_prod]
    positivity
  intro I n A S x z y s hn an cap X Y av ay mx my o ds
  obtain ⟨R,rs,dr,g,pre⟩ := select hn x z ds ((o.xn i).trans an) ((o.zn i).trans an)
    o.pair (fun a ha => (o.cell a ha).on.perspective)
  obtain ⟨F,nf,sf,van⟩ := exception g
  obtain ⟨T,tr,dt,ok⟩ := remove_first (anchors := g) (o.sub rs) an i dr av (fun _ h => mx _ (rs h)) F nf
    (sf.trans (le_max_right ..)) van
  have dbl : 2 * (2 * budget M C) = 4 * budget M C := by ring
  obtain ⟨r,t,rt,U,ut,du,f,nf',eq⟩ :=
    pivot_rows (o.sub (tr.trans rs)) cap hk m hn an dt
      (by rw [dbl]; exact ay : avoids Y n (2*(2*budget M C)) 6)
      (fun _ h => my _ (rs (tr h)))
      (fun _ h => pre _ (tr h)) i j l ij il jl ok
  rw [dbl] at du
  exact ⟨r,t,rt,U,ut.trans (tr.trans rs),du,f,nf',eq⟩

theorem local_sparse (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L d →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → K*S.card < n^2 := by
  obtain ⟨d,L,B,lp,bp,force⟩ := local_ratio ι hk m i j l ij il jl K hK
  have cp : 0 < colCost B * 3 := by unfold colCost; positivity
  obtain ⟨M,small⟩ := Spatial.agreement_sparse k (colCost B * 3) hk cp
  refine ⟨d,L,M + colCost B * k + 1,lp,?_⟩
  intro I n A S x z y s hn an cap X Y ax ay mx my o
  have h : 0 < n := by omega
  by_contra! dense
  obtain ⟨i,j,ij,T,ts,dt,f,_,eq⟩ := force h an cap ax ay mx my o dense
  obtain ⟨U,ut,du,g,gg⟩ :=
    paired_ratios (o.sub ts) h an cap (by omega) dt i j ij f eq
  obtain ⟨u,v,nu,nv,bound⟩ :=
    separate (o.sub (ut.trans ts)) h du i j ij f g (fun a ha => eq a (ut ha)) gg
  exact bound.not_gt (small n (by omega) A an cap u v (fun p _ => nu p) (fun p _ => nv p))

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.local_sparse
