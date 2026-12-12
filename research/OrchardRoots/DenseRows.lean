import RowRatio

/-!
# Accounting for the original lines while restricting rows
-/
namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

variable {ι I X : Type} {A : Finset P} {S : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K : ℕ}

structure Table (A : Finset P) (S : Finset I) (x z : I → ι → P)
    (y : I → P) (s : I → ι → ℝ) : Prop where
  mx : ∀ a ∈ S, ∀ i, x a i ∈ A
  mz : ∀ a ∈ S, ∀ i, z a i ∈ A
  my : ∀ a ∈ S, y a ∈ A
  cell : ∀ a ∈ S, Cell (x a) (z a) (y a) (s a)
  sameX : ∀ a ∈ S, ∀ b ∈ S, ∀ i, x a i = x b i → x a = x b
  sameZ : ∀ a ∈ S, ∀ b ∈ S, ∀ i, z a i = z b i → z a = z b
  pair : ∀ a ∈ S, ∀ b ∈ S, x a = x b → z a = z b → a = b
  pivot : ∀ a ∈ S, ∀ b ∈ S, x a = x b → y a = y b → a = b

lemma Table.sub (o : Table A S x z y s) {T : Finset I} (ts : T ⊆ S) : Table A T x z y s :=
  ⟨fun _ h => o.mx _ (ts h),fun _ h => o.mz _ (ts h),fun _ h => o.my _ (ts h),
    fun _ h => o.cell _ (ts h),fun _ h _ g => o.sameX _ (ts h) _ (ts g),
    fun _ h _ g => o.sameZ _ (ts h) _ (ts g),fun _ h _ g => o.pair _ (ts h) _ (ts g),
    fun _ h _ g => o.pivot _ (ts h) _ (ts g)⟩

lemma label_count (f : I → ι → P) (i : ι) (mem : ∀ a ∈ S, ∀ l, f a l ∈ A)
    (same : ∀ a ∈ S, ∀ b ∈ S, ∀ l, f a l = f b l → f a = f b) :
    (S.image f).card ≤ A.card := by
  refine card_le_card_of_injOn (fun w => w i) ?_ ?_
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    exact mem a ha i
  intro u hu v hv e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact same a ha b hb i e

lemma Table.xn (o : Table A S x z y s) (i : ι) : (S.image x).card ≤ A.card :=
  label_count x i o.mx o.sameX
lemma Table.zn (o : Table A S x z y s) (i : ι) : (S.image z).card ≤ A.card :=
  label_count z i o.mz o.sameZ

def sectionAt (S : Finset I) (f : I → X) (b : X) :=
  S.filter fun a => f a = b

lemma survive (f : I → X) (keep : I → Prop) [DecidablePred keep] (size : (S.image f).card ≤ n)
    (dense : n^2 ≤ K * S.card)
    (loss : ∀ b ∈ S.image f, 2*K * ((sectionAt S f b).filter fun a => ¬ keep a).card ≤ n) :
    n^2 ≤ (2*K) * (S.filter keep).card := by
  let bad := S.filter fun a => ¬ keep a
  have hf : Set.MapsTo f (↑bad) (↑(S.image f)) :=
    fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  have low : (2*K) * bad.card ≤ n^2 := by
    rw [card_eq_sum_card_fiberwise hf,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S.image f, n := by
        refine sum_le_sum fun b hb => ?_
        have eq : bad.filter (fun a => f a = b) =
            (sectionAt S f b).filter (fun a => ¬ keep a) := by
          ext a
          simp only [bad,sectionAt,mem_filter]
          tauto
        rw [eq]
        exact loss b hb
      _ ≤ _ := by rw [sum_const,smul_eq_mul,sq]; exact Nat.mul_le_mul_right _ size
  have split : (S.filter keep).card + bad.card = S.card := card_filter_add_card_filter_not _
  rw [← split,Nat.mul_add] at dense
  rw [mul_assoc] at low ⊢
  omega

lemma dense_nonempty (hn : 0 < n) (d : n^2 ≤ K * S.card) : S.Nonempty := by
  by_contra! e
  rw [e,card_empty,mul_zero] at d
  exact (show 0 < n^2 by positivity).not_ge d

lemma color {B : Type} [Fintype B] (c : I → B) (hn : 0 < n) (d : n^2 ≤ K * S.card) :
    ∃ b, ∃ T ⊆ S, n^2 ≤ K * Fintype.card B * T.card ∧ ∀ u ∈ T, c u = b := by
  obtain ⟨b,_,maxb⟩ := (S.image c).exists_max_image (fun b => (sectionAt S c b).card)
    ((dense_nonempty hn d).image _)
  have hw : Set.MapsTo c (↑S) (↑(S.image c)) := fun _ h => mem_image_of_mem _ h
  refine ⟨b,sectionAt S c b,filter_subset ..,?_,fun u hu => (mem_filter.mp hu).2⟩
  apply d.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [card_eq_sum_card_fiberwise hw]
  exact (sum_le_sum maxb).trans (by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _))

def avoids (A : Finset P) (n K d : ℕ) : Prop :=
  ∀ f : Curve, f ≠ 0 → f.totalDegree ≤ d → K*(A.filter fun p => value f p = 0).card ≤ n

lemma avoids.few {d L : ℕ} (av : avoids A n K d) (lk : L ≤ K)
    (f : Curve) (nz : f ≠ 0) (small : f.totalDegree ≤ d)
    (p : I → P) (inj : Set.InjOn p (↑S))
    (mem : ∀ a ∈ S, p a ∈ A) (van : ∀ a ∈ S, value f (p a) = 0) :
    L*S.card ≤ n := by
  apply le_trans _ (av f nz small)
  exact Nat.mul_le_mul lk (card_le_card_of_injOn p (fun a ha =>
    mem_filter.mpr ⟨mem a ha,van a ha⟩) inj)

lemma section_inj (o : Table A S x z y s) (w : ι → P) :
    Set.InjOn y (↑(sectionAt S x w)) := by
  intro a ha b hb e
  obtain ⟨aa,ae⟩ := mem_filter.mp ha
  obtain ⟨bb,be⟩ := mem_filter.mp hb
  exact o.pivot a aa b bb (ae.trans be.symm) e

lemma remove_stuck {J : Type} {d : ℕ} {anchors : J → ι → P}
    (o : Table A S x z y s) (an : A.card ≤ n) (i : ι)
    (dS : n^2 ≤ K*S.card) (av : avoids A n (4*K) d)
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
    (fun a ha => o.mx a (h a ha).1 i) (fun a ha => ch _ (h a ha).2.2)
  intro a ha b hb e
  obtain ⟨as',az,_⟩ := h a ha
  obtain ⟨bs,bz,_⟩ := h b hb
  exact o.pair a as' b bs (o.sameX a as' b bs i e) (az.trans bz.symm)
