import Mathlib

/-!
# Simultaneous transfers and disjoint supports

If a positive proportion of pairs (record, anchor) are usable, and only
a small number of anchors send one record to a prescribed carrier, then
many records admit the same list of transfers on distinct carriers.
A second selection makes all the families disjoint on the level of actual carriers.
-/
namespace OrchardRoots
open Finset
open scoped Classical
noncomputable section

namespace Transfer

variable {I U Q : Type}

/-- Select records whose usable anchor set has at least half the given density. -/
lemma substantial (T : Finset I) (A : Finset U) (good : I → Finset U)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (ht : T.card ≤ n^2) (ha : A.card ≤ n^3) (sub : ∀ t ∈ T, good t ⊆ A)
    (many : δ * (n : ℝ)^5 ≤ ↑(∑ t ∈ T, (good t).card)) :
    ∃ S ⊆ T, δ/2 * (n : ℝ)^2 ≤ S.card ∧
      ∀ t ∈ S, δ/2 * (n : ℝ)^3 ≤ (good t).card := by
  let large (t : I) := δ/2 * (n : ℝ)^3 ≤ (good t).card
  let S := T.filter large
  refine ⟨S,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have row (t : I) (h : t ∈ T) : ((good t).card : ℝ) ≤
      (if large t then (n : ℝ)^3 else 0) + δ/2 * (n : ℝ)^3 := by
    split
    · exact le_add_of_le_of_nonneg
        (by exact_mod_cast ((card_le_card (sub t h)).trans ha)) (by positivity)
    · next hx => rw [zero_add]; exact (lt_of_not_ge hx).le
  have budget : δ * (n : ℝ)^5 ≤ S.card * (n : ℝ)^3 + (n : ℝ)^2 * (δ/2 * (n : ℝ)^3) := by
    rw [Nat.cast_sum] at many
    refine many.trans ((sum_le_sum row).trans ?_)
    rw [sum_add_distrib,← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)^3 by positivity)
  linarith

/-- Remove all anchors hitting one of the forbidden carriers. -/
lemma avoid (D : Finset U) (loc : U → Q) (forbidden : Finset Q)
    {b : ℕ} (few : ∀ q, (D.filter (fun u => loc u = q)).card ≤ b) :
    D.card ≤ (D.filter (fun u => loc u ∉ forbidden)).card + forbidden.card * b := by
  have hm : Set.MapsTo loc (↑(D.filter (fun u => loc u ∈ forbidden))) (↑forbidden) :=
    fun _ h => (mem_filter.mp h).2
  have upper : (D.filter (fun u => loc u ∈ forbidden)).card ≤ forbidden.card * b := by
    rw [card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ _ ∈ forbidden, b := by
        refine sum_le_sum fun q _ => le_trans (card_le_card ?_) (few q)
        exact filter_subset_filter _ (filter_subset ..)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have h := card_filter_add_card_filter_not (s := D) (fun u => loc u ∈ forbidden)
  omega

lemma popular (S : Finset I) (A : Finset U) (choices : I → Finset U)
    {B : ℝ} (hB : 0 < B) (hs : S.Nonempty) (ha : (A.card : ℝ) ≤ B)
    (sub : ∀ t ∈ S, choices t ⊆ A) {ρ : ℝ} (hr : 0 < ρ)
    (many : ∀ t ∈ S, ρ * B ≤ (choices t).card) :
    ∃ u ∈ A, ρ * S.card ≤ ((S.filter (fun t => u ∈ choices t)).card : ℝ) := by
  obtain ⟨t,ht⟩ := hs
  have pos : 0 < ((choices t).card : ℝ) := lt_of_lt_of_le (by positivity) (many t ht)
  have hn : A.Nonempty := (card_pos.mp (by exact_mod_cast pos : 0 < (choices t).card)).mono (sub t ht)
  let hits (u) := S.filter (fun t => u ∈ choices t)
  obtain ⟨u,hu,hm⟩ := A.exists_max_image (fun u => (hits u).card) hn
  refine ⟨u,hu,?_⟩
  have total : (∑ t ∈ S, (choices t).card) = ∑ a ∈ A, (hits a).card := by
    calc
      _ = ∑ t ∈ S, (A.filter (fun a => a ∈ choices t)).card := by
        refine sum_congr rfl fun i hi => congrArg card ?_
        ext x
        rw [mem_filter]
        exact ⟨fun h => ⟨sub i hi h,h⟩,fun h => h.2⟩
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i a => a ∈ choices i)
  apply le_of_mul_le_mul_left _ hB
  calc
    _ = ∑ _ ∈ S, ρ * B := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ t ∈ S, ((choices t).card : ℝ) := sum_le_sum many
    _ = ∑ a ∈ A, ((hits a).card : ℝ) := by rw [← Nat.cast_sum,← Nat.cast_sum,total]
    _ ≤ ∑ _ ∈ A, ((hits u).card : ℝ) := sum_le_sum (fun a h => Nat.cast_le.mpr (hm a h))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)

/-- The set of forbidden carriers includes the base carrier.
At step r the at most r+1 forbidden carriers use up at most δ/4 of n³. -/
theorem choose_many (T : Finset I) (A : Finset U) (good : I → Finset U)
    (base : I → Q) (loc : U → I → Q) (m n k : ℕ) {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (ht : T.card ≤ n^2) (ha : A.card ≤ n^3) (sub : ∀ t ∈ T, good t ⊆ A)
    (many : δ * (n : ℝ)^5 ≤ ↑(∑ t ∈ T, (good t).card))
    (few : ∀ t ∈ T, ∀ q, ((good t).filter fun u => loc u t = q).card ≤ k * n^2)
    (size : (m : ℝ) * k ≤ δ/4 * n) :
    ∃ S ⊆ T, δ/2 * (δ/4)^m * (n : ℝ)^2 ≤ S.card ∧
      ∃ F : Finset U, F.card = m ∧ ∀ t ∈ S,
        δ/2 * (n : ℝ)^3 ≤ (good t).card ∧
        (∀ u ∈ F, u ∈ good t ∧ loc u t ≠ base t) ∧ Set.InjOn (fun u => loc u t) (↑F) := by
  induction m with
  | zero =>
    obtain ⟨S,st,h,rich⟩ := substantial T A good hn hδ ht ha sub many
    refine ⟨S,st,by simpa using h,∅,rfl,?_⟩
    intro t hmem
    exact ⟨rich t hmem,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨S,st,hs,F,hF,valid⟩ := ih
      (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ r))
        (Nat.cast_nonneg _)) size)
    have hpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
    have sn : S.Nonempty := card_pos.mp (by exact_mod_cast hpos)
    let bad (t : I) := insert (base t) (F.image fun u => loc u t)
    let choices (t : I) := (good t).filter (fun u => loc u t ∉ bad t)
    have sb (t) (h : t ∈ S) : choices t ⊆ A := (filter_subset ..).trans (sub t (st h))
    have baseLarge : ∀ t ∈ S, δ/2 * (n : ℝ)^3 ≤ (good t).card := fun t h => (valid t h).1
    have available (t) (h : t ∈ S) : δ/4 * (n : ℝ)^3 ≤ (choices t).card := by
      have small : (bad t).card ≤ r + 1 := by
        unfold bad
        exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq hF) 1)
      have hle : ((good t).card : ℝ) ≤
          (choices t).card + ((bad t).card : ℝ) * ((k : ℝ) * n^2) := by
        exact_mod_cast avoid (good t) (fun u => loc u t) (bad t) (few t (st h))
      have lost : ((bad t).card : ℝ) * ((k : ℝ) * n^2) ≤ δ/4 * (n : ℝ)^3 := by
        calc
          _ = ((bad t).card : ℝ) * k * (n : ℝ)^2 := by ring
          _ ≤ (δ/4 * n) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (Nat.cast_nonneg _)).trans size)
            (sq_nonneg _)
          _ = _ := by ring
      linarith [baseLarge t h]
    obtain ⟨u,_,hu⟩ := popular S A choices (show 0 < (n : ℝ)^3 by positivity)
      sn (by exact_mod_cast ha) sb (show 0 < δ/4 by positivity) available
    let V := S.filter (fun t => u ∈ choices t)
    have hv : δ/2 * (δ/4)^r.succ * (n : ℝ)^2 ≤ V.card := by
      rw [pow_succ]
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hs
        (show 0 ≤ δ/4 by positivity)).trans hu)
    have hne : V.Nonempty :=
      card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity) hv : 0 < (V.card : ℝ)))
    obtain ⟨v,hv'⟩ := hne
    have un : u ∉ F := fun h =>
      (mem_filter.mp (show u ∈ choices v from (mem_filter.mp hv').2)).2
        (mem_insert_of_mem (mem_image_of_mem _ h))
    refine ⟨V,(filter_subset ..).trans st,hv,insert u F,by rw [card_insert_of_notMem un,hF],?_⟩
    intro t h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hgood,hbad⟩ := mem_filter.mp h₂
    obtain ⟨hrich,hvalid,hinj⟩ := valid t h₁
    have fresh (w) (hw : w ∈ F) : loc u t ≠ loc w t :=
      fun e => hbad (mem_insert_of_mem (mem_image.mpr ⟨w,hw,e.symm⟩))
    refine ⟨hrich,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact ⟨hgood,fun e => hbad (mem_insert.mpr (.inl e))⟩
      · exact hvalid w hw'
    · intro w hw y hy e
      rcases mem_insert.mp hw with rfl | hww <;> rcases mem_insert.mp hy with rfl | hyy
      · rfl
      · exact (fresh _ hyy e).elim
      · exact (fresh _ hww e.symm).elim
      · exact hinj hww hyy e

/-- A maximal collection of pairwise disjoint carrier sets has the required
size because every carrier occurs at most K times in each slot. -/
theorem packing {W : Type} (V : Finset I) (A : Finset W) (loc : W → I → Q)
    (K : ℕ) (ha : A.Nonempty)
    (few : ∀ j ∈ A, ∀ q, (V.filter (fun t => loc j t = q)).card ≤ K) :
    ∃ R ⊆ V, V.card ≤ R.card * (A.card^2 * K) ∧
      ∀ u ∈ R, ∀ v ∈ R, ∀ i ∈ A, ∀ j ∈ A, loc i u = loc j v → u = v := by
  let ok (R : Finset I) := ∀ u ∈ R, ∀ v ∈ R, ∀ i ∈ A, ∀ j ∈ A, loc i u = loc j v → u = v
  let pool := V.powerset.filter ok
  have empty : ∅ ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [ok]⟩
  obtain ⟨R,hr,maximal⟩ := pool.exists_max_image card ⟨∅,empty⟩
  have rv : R ⊆ V := mem_powerset.mp (mem_filter.mp hr).1
  have good : ok R := (mem_filter.mp hr).2
  let nb (u : I) := A.biUnion (fun i => A.biUnion (fun j =>
    V.filter (fun t => loc j t = loc i u)))
  have covered : V ⊆ R.biUnion nb := by
    intro t ht
    by_contra bad
    have disj (u) (hu : u ∈ R) (i) (hi : i ∈ A) (j) (hj : j ∈ A) : loc j t ≠ loc i u :=
      fun e => bad (mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr
        ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ht,e⟩⟩⟩⟩)
    have expand : ok (insert t R) := by
      intro u hu v hv i hi j hj e
      rcases mem_insert.mp hu with rfl | h₁ <;> rcases mem_insert.mp hv with rfl | h₂
      · rfl
      · exact (disj v h₂ j hj i hi e).elim
      · exact (disj u h₁ i hi j hj e.symm).elim
      · exact good u h₁ v h₂ i hi j hj e
    have ht' : t ∉ R := fun h => disj t h _ ha.choose_spec _ ha.choose_spec rfl
    have h := maximal (insert t R)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht rv),expand⟩)
    rw [card_insert_of_notMem ht'] at h
    omega
  have row (u : I) : (nb u).card ≤ A.card^2 * K := by
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ A, A.card * K := by
        refine sum_le_sum fun i _ => card_biUnion_le.trans ?_
        exact (sum_le_sum (fun j hj => few j hj (loc i u))).trans_eq (by rw [sum_const,smul_eq_mul])
      _ = _ := by rw [sum_const,smul_eq_mul,sq,mul_assoc]
  refine ⟨R,rv,?_,good⟩
  calc
    _ ≤ _ := card_le_card covered
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ R, A.card^2 * K := sum_le_sum fun u _ => row u
    _ = _ := by rw [sum_const,smul_eq_mul]

#print axioms choose_many
#print axioms packing

end Transfer
end
end OrchardRoots
