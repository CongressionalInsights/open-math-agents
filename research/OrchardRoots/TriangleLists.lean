import ParallelCopies

/-!
# Code lists indexed by actual ordered pairs of points
-/
namespace OrchardRoots.Spatial
open Finset Homot
open scoped Classical
noncomputable section

/-- A fixed direction from a fixed point costs at most the spatial cap. -/
lemma in_direction {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (p : Space) (d : Plane) (h : ∀ q ∈ T, ∃ s : ℝ, q-p = s • lift d) :
    T.card ≤ k := by
  apply cap T sub p (lift d)
  intro q hq
  obtain ⟨s,e⟩ := h q hq
  exact ⟨s,by rw [← e,add_sub_cancel]⟩

lemma fixed_start {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (p : Space) (d : Plane) (h : ∀ q ∈ T, p.1 ≠ q.1 ∧ dir p q = d) : T.card ≤ k := by
  apply in_direction cap sub p d
  intro q hq
  obtain ⟨a,b⟩ := h q hq
  exact ⟨-(p.1-q.1),by rw [neg_smul,← b,← along a,neg_sub]⟩

lemma fixed_end {P T : Finset Space} {k : ℕ} (cap : Capped P k) (sub : T ⊆ P)
    (r : Space) (d : Plane) (h : ∀ q ∈ T, q.1 ≠ r.1 ∧ dir q r = d) : T.card ≤ k := by
  apply in_direction cap sub r d
  intro q hq
  obtain ⟨a,b⟩ := h q hq
  exact ⟨q.1-r.1,by rw [← b,← along a]⟩

def active (D : Finset Plane) (n B : ℕ) (p q r : Space) : Prop :=
  valid D p r ∧ valid D q r ∧ dir p r ≠ dir q r ∧ n ≤ B*(pencil D p q).card

def options (D : Finset Plane) (n B : ℕ) (P : Finset Space) (x : Base) :=
  P.filter fun q => active D n B x.1 q x.2

def labels (D : Finset Plane) (n B : ℕ) (P : Finset Space) (x : Base) : Finset Key :=
  (options D n B P x).image fun q => code x q D

lemma options_bound {P : Finset Space} {D : Finset Plane} {k : ℕ} (cap : Capped P k)
    (n B : ℕ) (x : Base) :
    (options D n B P x).card ≤ k*(labels D n B P x).card := by
  apply card_le_mul_card_image
  intro z _
  refine fixed_end cap (Subset.trans (filter_subset ..) (filter_subset ..)) x.2 z.2.2 ?_
  intro q hq
  obtain ⟨u,e⟩ := mem_filter.mp hq
  have v : active D n B x.1 q x.2 := (mem_filter.mp u).2
  exact ⟨v.2.1.1,congrArg (fun s => s.2.2) e⟩

lemma options_rich {D : Finset Plane} {n B : ℕ} {p q r : Space} (hb : 0 < B)
    (large : 2*B ≤ n) (h : active D n B p q r) :
    2 ≤ (pencil D p q).card :=
  Nat.le_of_mul_le_mul_right ((large.trans h.2.2.2).trans_eq (Nat.mul_comm ..)) hb

lemma overlap {P : Finset Space} {D : Finset Plane} {n B : ℕ} (sep : separated D)
    (hb : 0 < B) (large : 2*B ≤ n) (x y : Base) :
    (labels D n B P x ∩ labels D n B P y).card ≤
      (hits P P (move x y)).card := by
  apply card_le_card_of_surjOn (fun q => code x q D)
  intro u hu
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp a
  obtain ⟨w,hw,e⟩ := mem_image.mp b
  obtain ⟨qp,h⟩ := mem_filter.mp hq
  obtain ⟨wp,t⟩ := mem_filter.mp hw
  have non : (direction x).1 ≠ (dir q x.2).1 :=
    fun eq => h.2.2.1 (sep h.1.2 h.2.1.2 eq)
  have eq := sync h.1 t.1 h.2.1 t.2.1 non (options_rich hb large h) e.symm
  exact ⟨q,mem_hits.mpr ⟨qp,by rw [eq]; exact wp⟩,rfl⟩

def peers (P R : Finset Space) (D : Finset Plane) (x : Base) :=
  (P ×ˢ R).filter fun y =>
    valid D x.1 x.2 ∧ valid D y.1 y.2 ∧ direction x = direction y

lemma peers_bound (P R : Finset Space) {k : ℕ} (cap : Capped R k)
    (D : Finset Plane) (x : Base) :
    (peers P R D x).card ≤ k*P.card := by
  let S := peers P R D x
  refine (card_le_mul_card_image S (f := Prod.fst) k ?_).trans (Nat.mul_le_mul_left _
    (card_le_card (image_subset_iff.mpr fun _ h =>
      (mem_product.mp (mem_filter.mp h).1).1)))
  intro p _
  let T := S.filter fun y => y.1 = p
  have inj : Set.InjOn (fun y : Base => y.2) (↑T) := by
    intro y hy z hz e
    exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) e
  rw [← card_image_of_injOn inj]
  refine fixed_start cap (image_subset_iff.mpr ?_) p (direction x) ?_
  · exact fun _ h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  intro r hr
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨m,e⟩ := mem_filter.mp hy
  have h := (mem_filter.mp m).2
  rw [← e]
  exact ⟨h.2.1.1,h.2.2.symm⟩

lemma match_inj (P R : Finset Space) (D : Finset Plane) (x : Base) :
    Set.InjOn (move x) (↑(peers P R D x)) := by
  intro y hy z hz e
  have h := (mem_filter.mp hy).2
  exact moves_injective h.1
    (T := peers P R D x) (fun _ hu => (mem_filter.mp hu).2.2) hy hz e

lemma matching {P R : Finset Space} {D : Finset Plane} {n B : ℕ} (x y : Base)
    (hy : y ∈ P ×ˢ R) (h : (labels D n B P x ∩ labels D n B P y).Nonempty) :
    y ∈ peers P R D x := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,b⟩ := mem_inter.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp a
  obtain ⟨w,hw,e⟩ := mem_image.mp b
  exact mem_filter.mpr ⟨hy,(mem_filter.mp hq).2.1,(mem_filter.mp hw).2.1,
    congrArg (fun l => l.2.1) e.symm⟩

theorem active_sparse (st : SecantBound) (k B C : ℕ) (hk : 0 < k) (hb : 0 < B) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(∑ x ∈ P ×ˢ R, (options D n B P x).card) < n^3 := by
  obtain ⟨M,hm,cov⟩ := available_codes st k B hk hb
  obtain ⟨N,hN⟩ := list_sparse (V:=Space) (I:=Base) (Z:=Key) k k M (C*k) hm (by positivity)
  refine ⟨max N (2*B),?_⟩
  intro n hn P R D pn rn dn cp cr cd sep
  have large := (le_max_right ..).trans hn
  obtain ⟨U,um,big⟩ := cov n large D dn cd
  have inside : ∀ x ∈ P ×ˢ R, labels D n B P x ⊆ U := by
    intro x _ t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have h := (mem_filter.mp hq).2
    have ne : x.1 ≠ q := fun e => h.2.2.1 (by rw [e])
    exact big x.1 q ne h.2.2.2 _ h.1.2 _ h.2.1.2
      (fun e => h.2.2.1 (sep h.1.2 h.2.1.2 e))
      (sec_pencil sep h.1 h.2.1 h.2.2.1)
  have sn : (P ×ˢ R).card ≤ n^2 := by rw [card_product,sq]; exact Nat.mul_le_mul pn rn
  have bound := hN n ((le_max_left ..).trans hn) P (P ×ˢ R) U (labels D n B P)
    pn cp sn um inside (fun x _ => ⟨peers P R D x,move x,
      (peers_bound P R cr D x).trans (Nat.mul_le_mul_left k pn),match_inj P R D x,
      fun y hy h => ⟨matching x y hy h,overlap sep hb large x y⟩⟩)
  refine lt_of_le_of_lt ?_ bound
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [mul_sum]
  exact sum_le_sum fun x _ => options_bound cp n B x

end
end OrchardRoots.Spatial
