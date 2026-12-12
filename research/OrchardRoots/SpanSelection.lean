import Mathlib

/-!
# Extracting a common list of tests on actual edges

Let a simple bipartite graph on at most n vertices per side have at least
n²/C edges. Give each right vertex a vector in a fixed finite-dimensional
space. Retain a positive fraction of the edges and select at most the
dimension many right vertices. The selected vertices are adjacent to
every retained left vertex in the original graph. Their vectors span the
vector of every retained right vertex.
-/

namespace OrchardRoots.Motion
open Finset Submodule
open scoped Classical
noncomputable section

variable {I X Z V : Type} [AddCommGroup V] [Module ℝ V]

theorem many_neighbors {S : Finset I} {n : ℕ} (x : I → X) (z : I → Z)
    (ne : S.Nonempty) (xn : (S.image x).card ≤ n) (zn : (S.image z).card ≤ n)
    (pair : ∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) :
    ∃ b ∈ S.image z, ∃ T ⊆ S, S.card^2 ≤ n^2 * T.card ∧
      ∀ u ∈ T, ∃ v ∈ S, x v = x u ∧ z v = b := by
  let fiber := fun a => S.filter (fun u => x u = a)
  let hits := fun b => S.filter fun u => b ∈ (fiber (x u)).image z
  have hm : Set.MapsTo x (↑S) (↑(S.image x)) := fun _ hu => mem_image_of_mem _ hu
  have hf (a : X) : ((fiber a).image z).card = (fiber a).card := by
    apply card_image_of_injOn
    intro u hu v hv e
    obtain ⟨us,ue⟩ := mem_filter.mp hu
    obtain ⟨vs,ve⟩ := mem_filter.mp hv
    exact pair u us v vs (ue.trans ve.symm) e
  have hh : ∑ b ∈ S.image z, (hits b).card =
      ∑ a ∈ S.image x, (fiber a).card^2 := by
    calc
      _ = ∑ u ∈ S, ((S.image z).filter fun b => b ∈ (fiber (x u)).image z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun b u => b ∈ (fiber (x u)).image z)
      _ = ∑ u ∈ S, (fiber (x u)).card := by
        refine sum_congr rfl fun u _ => ?_
        rw [← hf]
        congr 1
        ext b
        rw [mem_filter,and_iff_right_iff_imp]
        exact fun h => Finset.image_mono z (filter_subset ..) h
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' hm (fun a => (fiber a).card)]
        exact sum_congr rfl fun a _ => by rw [sum_const, smul_eq_mul, sq]
  obtain ⟨b,hb,hmax⟩ := (S.image z).exists_max_image (fun b => (hits b).card) (ne.image _)
  refine ⟨b,hb,hits b,filter_subset ..,?_,?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (S.image x) (fun _ => (1:ℕ))
      (fun a => (fiber a).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at cs
    calc
      _ = (∑ a ∈ S.image x, (fiber a).card)^2 := congrArg (· ^ 2) (card_eq_sum_card_fiberwise hm)
      _ ≤ _ := cs
      _ ≤ n * (n * (hits b).card) := by
        rw [← hh]
        exact Nat.mul_le_mul xn ((sum_le_sum hmax).trans
          (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ zn))
      _ = _ := by ring
  intro u hu
  obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_filter.mp hu).2
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,eq⟩

def generated (f : Z → V) (B : Finset Z) := span ℝ (f '' (B : Set Z))

lemma gen_finite (f : Z → V) (B : Finset Z) : Module.Finite ℝ (generated f B) :=
  Module.Finite.of_fg (fg_span ((finite_toSet B).image f))

lemma gen_step (f : Z → V) (B : Finset Z) {b : Z} (h : f b ∉ generated f B) :
    Module.finrank ℝ (generated f B) < Module.finrank ℝ (generated f (insert b B)) := by
  have := gen_finite f (insert b B)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (span_mono (Set.image_mono (coe_subset.mpr (subset_insert ..)))) ?_
  exact fun e => h (e (subset_span ⟨b,mem_insert_self ..,rfl⟩))

lemma gen_max (f : Z → V) (B : Finset Z)
    (W : Submodule ℝ V) [Module.Finite ℝ W] (h : ∀ b, f b ∈ W) :
    Module.finrank ℝ (generated f B) ≤ Module.finrank ℝ W := by
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨b,_,rfl⟩
  exact h b

def budget : ℕ → ℕ → ℕ
  | 0, C => 2*C
  | m+1, C => max (2*C) (budget m ((2*C)^2))

theorem budget_pos (m C : ℕ) (h : 0 < C) : 0 < budget m C := by
  cases m <;> rw [budget]
  · omega
  · exact lt_max_of_lt_left (by omega)

lemma kept_size {n C s t : ℕ} (hn : 0 < n) (d : n^2 ≤ 2*C*s) (h : s^2 ≤ n^2*t) :
    n^2 ≤ (2*C)^2*t := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
  calc
    _ = (n^2)^2 := by ring
    _ ≤ (2*C*s)^2 := Nat.pow_le_pow_left d _
    _ = (2*C)^2*s^2 := by ring
    _ ≤ (2*C)^2 * (n^2*t) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem select_aux (x : I → X) (z : I → Z) (f : Z → V) (W : Submodule ℝ V)
    [Module.Finite ℝ W] (hw : ∀ b, f b ∈ W) (good : I → Z → Prop)
    (respect : ∀ u v, x u = x v → good v (z v) → good u (z v))
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∀ (B : Finset Z) (S : Finset I) (C : ℕ),
      Module.finrank ℝ W ≤ Module.finrank ℝ (generated f B) + m →
      n^2 ≤ C * S.card → (S.image x).card ≤ n → (S.image z).card ≤ n →
      (∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v) →
      (∀ u ∈ S, good u (z u)) → (∀ u ∈ S, ∀ b ∈ B, good u b) →
      ∃ H : Finset Z, H.card ≤ B.card + m ∧ ∃ T ⊆ S, n^2 ≤ budget m C * T.card ∧
        ∀ u ∈ T, f (z u) ∈ generated f H ∧ ∀ b ∈ H, good u b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B S C dim dense xn zn pair hs hb
    let cover := fun u => f (z u) ∈ generated f B
    by_cases many : n^2 ≤ 2*C * (S.filter cover).card
    · refine ⟨B,Nat.le_add_right .., S.filter cover, filter_subset .., ?_, ?_⟩
      · refine many.trans (Nat.mul_le_mul_right _ ?_)
        cases m <;> simp [budget]
      intro u hu
      exact ⟨(mem_filter.mp hu).2, hb u (mem_filter.mp hu).1⟩
    let R := S.filter fun u => ¬ cover u
    have sub : R ⊆ S := filter_subset ..
    have dr : n^2 ≤ 2*C * R.card := by
      have count : (S.filter cover).card + R.card = S.card := card_filter_add_card_filter_not _
      have e := Nat.mul_le_mul_left 2 dense
      rw [← count,Nat.mul_add] at e
      rw [mul_assoc] at many ⊢
      omega
    have ne : R.Nonempty := by
      by_contra! he
      rw [he,card_empty,mul_zero] at dr
      exact (by positivity : 0 < n^2).not_ge dr
    have xb := (card_le_card (image_mono x sub)).trans xn
    have zb := (card_le_card (image_mono z sub)).trans zn
    obtain ⟨b,bb,T,st,mass,adj⟩ := many_neighbors x z ne xb zb
      (fun u hu v hv => pair u (sub hu) v (sub hv))
    have step : f b ∉ generated f B := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp bb
      exact (mem_filter.mp hu).2
    have inc := gen_step f B step
    have mx := gen_max f (insert b B) W hw
    cases m with
    | zero => omega
    | succ m =>
      have ts := st.trans sub
      have more : ∀ u ∈ T, ∀ a ∈ insert b B, good u a := by
        intro u hu a ha
        rcases mem_insert.mp ha with rfl | old
        · obtain ⟨v,hv,e,rfl⟩ := adj u hu
          exact respect u v e.symm (hs v (sub hv))
        exact hb u (ts hu) _ old
      obtain ⟨H,hH,U,su,dm,ok⟩ := ih m (Nat.lt_succ_self _) (insert b B) T ((2*C)^2)
        (by omega) (kept_size hn dr mass) ((card_le_card (image_mono x ts)).trans xn)
        ((card_le_card (image_mono z ts)).trans zn)
        (fun u hu v hv => pair u (ts hu) v (ts hv)) (fun u hu => hs u (ts hu)) more
      refine ⟨H,?_,U,su.trans ts,dm.trans (Nat.mul_le_mul_right _ ?_),ok⟩
      · have := card_insert_le b B
        omega
      rw [budget]
      exact le_max_right ..

theorem select_generators {S : Finset I} {n C : ℕ} (hn : 0 < n)
    (x : I → X) (z : I → Z) (f : Z → V) (W : Submodule ℝ V) [Module.Finite ℝ W]
    (hw : ∀ b, f b ∈ W) (rel : X → Z → Prop)
    (dense : n^2 ≤ C * S.card) (xn : (S.image x).card ≤ n) (zn : (S.image z).card ≤ n)
    (pair : ∀ u ∈ S, ∀ v ∈ S, x u = x v → z u = z v → u = v)
    (hs : ∀ u ∈ S, rel (x u) (z u)) :
    ∃ H : Finset Z, H.card ≤ Module.finrank ℝ W ∧
      ∃ T ⊆ S, n^2 ≤ budget (Module.finrank ℝ W) C * T.card ∧
        ∀ u ∈ T, f (z u) ∈ generated f H ∧ ∀ b ∈ H, rel (x u) b := by
  simpa only [card_empty,zero_add] using
    select_aux x z f W hw (fun u => rel (x u)) (fun u v e h => e.symm ▸ h)
      hn (Module.finrank ℝ W) ∅ S C (Nat.le_add_left _ _) dense xn zn pair hs (by simp)

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.select_generators
