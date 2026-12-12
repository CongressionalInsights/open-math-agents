import DenseRows

namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

variable {ι I J : Type} [Fintype ι] {A : Finset P} {S : Finset I} {anchors : J → ι → P}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K k d : ℕ}

omit [Fintype ι] in
lemma row_mem {b : ι → P} {a : I} : a ∈ sectionAt S x b ↔ a ∈ S ∧ x a = b := by
  unfold sectionAt
  exact @Finset.mem_filter _ (fun a => x a = b) (fun _ => Classical.propDecidable _) _ _

lemma one_row (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι)
    (av : avoids A n (2*K) d) (hd : 6 ≤ d)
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
    exact tiny (av.few le_rfl F nz (hF.trans hd) y (section_inj o w)
      (fun _ ha => o.my _ (sub ha)) vant)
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
  · exact fun a ha => o.my a (sub (mem_filter.mp ha).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)

def rowCost (ι : Type) [Fintype ι] (M C : ℕ) := 4 * budget M C * Fintype.card (ι × ι)

lemma many_rows (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι) (hn : 0 < n) (an : A.card ≤ n)
    (dense : n^2 ≤ K * S.card) (av : avoids A n (2*K) d) (hd : 6 ≤ d)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ (2*K) * Fintype.card (ι × ι) * T.card ∧
      ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  choose r t rt f nf hit using one_row o cap hk m av hd pre i j l ij il jl ok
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

theorem dense_ratio (ι : Type) [Fintype ι] (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (C : ℕ) (hc : 0 < C) :
    ∃ D L B : ℕ, 0 < L ∧ 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      0 < n → A.card ≤ n → Capped A k → avoids A n L D →
      Table A S x z y s → n^2 ≤ C * S.card →
      ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧
        ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  obtain ⟨M,select⟩ := prepare ι
  have card : 2 < (univ : Finset ι).card := by rw [card_univ]; omega
  obtain ⟨i,j,l,_,_,_,ij,il,jl⟩ := two_lt_card_iff.mp card
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  have pos := budget_pos M C hc
  have pc : 0 < Fintype.card ι := by omega
  refine ⟨max 6 d,4*budget M C,rowCost ι M C,by positivity,?_,?_⟩
  · rw [rowCost,Fintype.card_prod]
    positivity
  intro I n A S x z y s hn an cap av o ds
  obtain ⟨R,rs,dr,g,pre⟩ := select hn x z ds ((o.xn i).trans an) ((o.zn i).trans an)
    o.pair (fun a ha => (o.cell a ha).on.perspective)
  obtain ⟨F,nf,sf,van⟩ := exception g
  obtain ⟨T,tr,dt,ok⟩ := remove_stuck (anchors := g) (o.sub rs) an i dr av F nf
    (sf.trans (le_max_right ..)) van
  have dbl : 2 * (2 * budget M C) = 4 * budget M C := by ring
  obtain ⟨r,t,rt,U,ut,du,f,nf',eq⟩ :=
    many_rows (o.sub (tr.trans rs)) cap hk m hn an dt
      (by rw [dbl]; exact av : avoids A n (2*(2*budget M C)) (max 6 d)) (le_max_left ..)
      (fun _ h => pre _ (tr h)) i j l ij il jl ok
  rw [dbl] at du
  exact ⟨r,t,rt,U,ut.trans (tr.trans rs),du,f,nf',eq⟩

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.dense_ratio
