import Positions

/-! Three-position extraction on the original record IDs.
The positions at a key form a set because each pair (key, position)
has at most one record. Every three-subset is counted. -/
namespace OrchardRoots.Triples
open Finset
open scoped Classical

private lemma linear_cost (t : ℕ) : t ≤ 2 + t.choose 3 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 2 ≤ t
    · have pos : 0 < t.choose 2 := Nat.choose_pos h
      rw [Nat.choose_succ_succ t 2]
      change t.succ ≤ 2 + (t.choose 2 + t.choose 3)
      omega
    · omega

theorem rich_cost (t : ℕ) (h : 3 ≤ t) : t ≤ 3 * t.choose 3 := by
  have pos : 0 < t.choose 3 := Nat.choose_pos h
  have := linear_cost t
  omega

variable {I K P : Type*} [DecidableEq K] [DecidableEq P]
def thirdCount (ids : Finset I) (key : I → K) : ℕ :=
  ∑ c ∈ ids.image key, (ids.filter (fun i => key i = c)).card.choose 3

theorem occupied_cost (ids : Finset I) (key : I → K) :
    ids.card ≤ 2 * (ids.image key).card + thirdCount ids key := by
  have hm : Set.MapsTo key (ids : Set I) (ids.image key : Set K) :=
    fun _ hi => mem_image_of_mem _ hi
  calc
    _ = ∑ c ∈ ids.image key, (ids.filter (fun i => key i = c)).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ c ∈ ids.image key, (2 + (ids.filter (fun i => key i = c)).card.choose 3) :=
      sum_le_sum (fun _ _ => linear_cost _)
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm _ 2]; rfl

theorem large_groups (ids : Finset I) (key : I → K)
    (rich : ∀ c ∈ ids.image key, 3 ≤ (ids.filter (fun i => key i = c)).card) :
    ids.card ≤ 3 * thirdCount ids key := by
  have hm : Set.MapsTo key (ids : Set I) (ids.image key : Set K) :=
    fun _ hi => mem_image_of_mem _ hi
  unfold thirdCount
  rw [mul_sum]
  exact (card_eq_sum_card_fiberwise hm).trans_le (sum_le_sum fun c hc =>
    rich_cost _ (rich c hc))

/-- A single pattern of exactly three distinct positions works at more than b
keys. Every retained (key,position) specifies exactly one original record. -/
theorem repeated_three (ids : Finset I) (key : I → K) (pos : I → P) (slots : Finset P)
    (hs : ∀ i ∈ ids, pos i ∈ slots)
    (hu : ∀ i ∈ ids, ∀ j ∈ ids, key i = key j → pos i = pos j → i = j)
    (b : ℕ) (budget : slots.card.choose 3 * b < thirdCount ids key) :
    ∃ pattern ⊆ slots, pattern.card = 3 ∧
      ∃ cells ⊆ ids.image key, b < cells.card ∧
        ∀ c ∈ cells, ∀ p ∈ pattern, ∃! i, i ∈ ids ∧ key i = c ∧ pos i = p := by
  let keys := ids.image key
  let fiber (c : K) := ids.filter (fun i => key i = c)
  let pat (c : K) := (fiber c).image pos
  have count (c : K) : (pat c).card = (fiber c).card := by
    apply card_image_of_injOn
    intro i hi j hj h
    obtain ⟨hi',ei⟩ := mem_filter.mp hi
    obtain ⟨hj',ej⟩ := mem_filter.mp hj
    exact hu i hi' j hj' (ei.trans ej.symm) h
  have sub (c : K) : pat c ⊆ slots := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact hs i (mem_filter.mp hi).1
  let patterns := slots.powersetCard 3
  let cells (t : Finset P) := keys.filter (fun c => t ⊆ pat c)
  have eq (c : K) : (patterns.filter (fun t => t ⊆ pat c)) = (pat c).powersetCard 3 := by
    ext t
    simp only [patterns,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (sub c),h.2⟩,h.1⟩⟩
  have total : (∑ t ∈ patterns, (cells t).card) = thirdCount ids key := by
    calc
      _ = ∑ c ∈ keys, (patterns.filter (fun t => t ⊆ pat c)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun t c => t ⊆ pat c)
      _ = _ := by simp_rw [eq,card_powersetCard,count]; rfl
  have hsum : (∑ _ ∈ patterns, b) < ∑ t ∈ patterns, (cells t).card := by
    rw [total,sum_const,smul_eq_mul]
    unfold patterns
    rwa [card_powersetCard]
  obtain ⟨t,ht,hb⟩ := exists_lt_of_sum_lt hsum
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
  refine ⟨t,ts,tc,cells t,filter_subset ..,hb,?_⟩
  intro c hc p hp
  obtain ⟨i,hi,e⟩ := mem_image.mp ((mem_filter.mp hc).2 hp)
  obtain ⟨a,d⟩ := mem_filter.mp hi
  exact ⟨i,⟨a,d,e⟩,fun j hj => hu j hj.1 i a (hj.2.1.trans d.symm) (hj.2.2.trans e.symm)⟩

#print axioms occupied_cost
#print axioms large_groups
#print axioms repeated_three
end OrchardRoots.Triples
