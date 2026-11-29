import OMAReductions.R_Green69_green_69_R1_H2_R1
import Mathlib.Data.Fintype.BigOperators

-- Credit: @CongressionalInsights

/-! Finite first-moment coloring and deletion with exact original edge indices. -/
namespace MatchingCore
open Finset
open scoped Classical

/-- Simultaneously match prescribed labels on bounded supports by one coloring. -/
theorem color_support {V I : Type*} [Fintype V] (E : Finset I) (s : I → Finset V)
    (k r : ℕ) (hk : 0 < k) (labels : I → V → Fin k)
    (arity : ∀ e ∈ E, (s e).card = r) :
    ∃ c : V → Fin k, E.card ≤ k^r * (E.filter fun e => ∀ v ∈ s e, c v = labels e v).card := by
  classical
  let D : Finset (V → Fin k) := univ
  let hit (e : I) (c : V → Fin k) := ∀ v ∈ s e, c v = labels e v
  have freq (e : I) (he : e ∈ E) : D.card = k^r * (D.filter (hit e)).card := by
    let K (v : V) : Finset (Fin k) := if v ∈ s e then {labels e v} else univ
    have eq : D.filter (hit e) = Fintype.piFinset K := by
      ext c
      simp only [D,mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
      constructor
      · intro h v
        by_cases hv : v ∈ s e
        · simpa [K,hv] using h v hv
        · simp [K,hv]
      · intro h v hv
        simpa [K,hv] using h v
    have sizes (v : V) : (K v).card = if v ∈ s e then 1 else k := by
      by_cases h : v ∈ s e <;> simp [K,h]
    rw [eq,Fintype.card_piFinset]
    simp_rw [sizes]
    rw [Finset.prod_ite]
    simp only [prod_const_one,one_mul,prod_const]
    have compl : (univ.filter fun v => v ∉ s e).card + (s e).card = Fintype.card V := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => v ∉ s e)
    rw [← pow_add,← arity e he,Nat.add_comm,compl]
    simp [D]
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := D) hit
  change (∑ e ∈ E, (D.filter (hit e)).card) = ∑ c ∈ D, (E.filter fun e => hit e c).card at dbl
  have sums := sum_congr (s₁ := E) rfl freq
  rw [← mul_sum,dbl,mul_sum] at sums
  by_contra! no
  have nonempty : D.Nonempty := ⟨fun _ => ⟨0,hk⟩,mem_univ _⟩
  have smaller := sum_lt_sum_of_nonempty nonempty (fun c _ => no c)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sums smaller
  change (∑ c ∈ D, k^r * (E.filter fun e => hit e c).card) < D.card * E.card at smaller
  rw [Nat.mul_comm D.card] at smaller
  omega

/-- Peel original edges. The threshold is real, with no rounding loss. -/
theorem peel {V I : Type*} [DecidableEq V] (P : Finset V) (E : Finset I)
    (block : I → Finset V) (sub : ∀ e ∈ E, block e ⊆ P) (t M : ℝ)
    (budget : M + t*P.card ≤ E.card) :
    ∃ S ⊆ P, ∃ T ⊆ E, (∀ e ∈ T, block e ⊆ S) ∧ M + t*S.card ≤ T.card ∧
      ∀ v ∈ S, t ≤ (T.filter fun e => v ∈ block e).card := by
  classical
  let edges (S : Finset V) := E.filter fun e => block e ⊆ S
  let cand := P.powerset.filter fun S => M+t*S.card ≤ (edges S).card
  have whole : edges P = E := filter_true_of_mem sub
  have hp : P ∈ cand := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,whole.symm ▸ budget⟩
  obtain ⟨S,hs,minimal⟩ := exists_min_image cand Finset.card ⟨P,hp⟩
  obtain ⟨ss,good⟩ := mem_filter.mp hs
  have hSP := mem_powerset.mp ss
  refine ⟨S,hSP,edges S,filter_subset ..,fun _ he => (mem_filter.mp he).2,good,?_⟩
  intro v hv
  by_contra! low
  have partition : edges (S.erase v) = (edges S).filter fun e => v ∉ block e := by
    ext e
    simp only [edges,mem_filter,subset_erase]
    tauto
  have cnt := card_filter_add_card_filter_not (s := edges S) (fun e => v ∈ block e)
  rw [← partition] at cnt
  have size : (S.erase v).card + 1 = S.card := card_erase_add_one hv
  have rcnt : (((edges S).filter fun e => v ∈ block e).card : ℝ) + (edges (S.erase v)).card = (edges S).card := by exact_mod_cast cnt
  have rsize : ((S.erase v).card : ℝ) + 1 = S.card := by exact_mod_cast size
  have eligible : S.erase v ∈ cand := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans hSP),?_⟩
    rw [← rsize] at good
    linarith only [good,low,rcnt]
  have := minimal (S.erase v) eligible
  omega
end MatchingCore

open MatchingCore Finset
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Green69_green_69_R1_H2_R1.H1 := by
  classical
  intro P δ hd dense
  let _ : DecidableEq (↥P) := fun a b => Classical.propDecidable (a = b)
  let block (e : (ℝ × ℝ) × (ℝ × ℝ)) := P.filter fun p => p ∈ line[ℝ,e.1,e.2]
  let E := (P ×ˢ P).filter fun e => e.1 ≠ e.2 ∧ (block e).card = 3
  let s (e : (ℝ × ℝ) × (ℝ × ℝ)) : Finset P := P.attach.filter fun (v : P) => (v : ℝ × ℝ) ∈ line[ℝ,e.1,e.2]
  let lab (e : (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) : Fin 3 :=
    if p = e.1 then 0 else if p = e.2 then 1 else 2
  have arity (e) (he : e ∈ E) : (s e).card = 3 := by
    have h := congrArg Finset.card (filter_attach (fun p : ℝ × ℝ => p ∈ line[ℝ,e.1,e.2]) P)
    simp only [card_map,card_attach] at h
    exact h.trans (mem_filter.mp he).2.2
  obtain ⟨col,keep⟩ := color_support E s 3 3 (by decide) (fun e (p : P) => lab e p.val) arity
  let c (p : ℝ × ℝ) : Fin 3 := if h : p ∈ P then col ⟨p,h⟩ else 0
  let rainbow := E.filter fun e => ∀ v ∈ s e, col v = lab e v.val
  have retained : E.card ≤ 27 * rainbow.card := by
    apply keep.trans
    rw [show (3:ℕ)^3 = 27 by decide]
  change δ*(P.card : ℝ)^2 ≤ E.card at dense
  have keep' : (E.card : ℝ) ≤ 27*(rainbow.card : ℝ) := by exact_mod_cast retained
  have cost : (δ/54)*(P.card : ℝ)^2 + ((δ/54)*P.card)*P.card ≤ rainbow.card := by
    nlinarith only [dense,keep']
  obtain ⟨S,sub,T,tr,supp,many,deg⟩ := peel P rainbow block (fun _ _ => filter_subset ..)
    ((δ/54)*P.card) ((δ/54)*(P.card : ℝ)^2) cost
  have orig : T ⊆ E := tr.trans (filter_subset ..)
  refine ⟨S,T,c,sub,orig.trans (filter_subset ..),?_,?_,?_⟩
  · intro e he
    obtain ⟨ne,three⟩ := (mem_filter.mp (orig he)).2
    refine ⟨ne,three,?_⟩
    intro p hp hl
    have hv : (⟨p,hp⟩ : P) ∈ s e := mem_filter.mpr ⟨mem_attach ..,hl⟩
    exact ⟨supp e he (mem_filter.mpr ⟨hp,hl⟩),by
      simpa only [c,dif_pos hp,lab] using (mem_filter.mp (tr he)).2 ⟨p,hp⟩ hv⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans many
  · intro v hv
    have eq : (T.filter fun e => v ∈ block e) = T.filter fun e => v ∈ line[ℝ,e.1,e.2] := by
      ext e
      simp [block,sub hv]
    simpa only [eq] using deg v hv
