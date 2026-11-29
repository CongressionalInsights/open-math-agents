import Mathlib

/-! Pin the first role of a tripartite triangle while counting original
opposite hyperedges. Each original triple receives exactly one ordering. -/
namespace PinnedTriples
open SimpleGraph SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rim (E : Finset (V × V × V)) (x : V) :=
  E.filter fun e => (∃ c, (x,e.2.1,c) ∈ E) ∧ (∃ b, (x,b,e.2.2) ∈ E)

/-- Each summand on the right counts a subfamily of the original triples, including
at most one diagonal triple for each spoke through x. -/
theorem total_rims (E : Finset (V × V × V)) [ExplicitDisjoint E] [Nonempty V]
    (δ : ℝ) (dense : δ*(Fintype.card V : ℝ)^2 ≤ E.card) :
    27*triangleRemovalBound (δ/9)*(Fintype.card V : ℝ)^3 ≤ ∑ x : V, ((rim E x).card : ℝ) := by
  classical
  have far : (graph E).FarFromTriangleFree (δ/9) := by
    apply farFromTriangleFree
    push_cast
    linarith only [dense]
  let table := univ.biUnion fun x : V => (rim E x).image (fun e => toTriangle (x,e.2))
  have cover : (graph E).cliqueFinset 3 ⊆ table := by
    intro s hs
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,he,hab,hac,hbc⟩ := graph_triple hij hik hjk
    obtain ⟨a',h⟩ := Graph.in₁₂_iff.mp hbc
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨(a',b,c),
      mem_filter.mpr ⟨h,Graph.in₀₁_iff.mp hab,Graph.in₀₂_iff.mp hac⟩,he⟩⟩
  have bound : ((graph E).cliqueFinset 3).card ≤ ∑ x : V, (rim E x).card :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have cnt := far.le_card_cliqueFinset
  simp only [Fintype.card_sum,Nat.cast_add] at cnt
  have realBound : (((graph E).cliqueFinset 3).card : ℝ) ≤ ∑ x : V, ((rim E x).card : ℝ) := by
    exact_mod_cast bound
  linarith only [cnt,realBound]

omit [DecidableEq V] in
/-- Each original edge has a unique opposite ordered pair. -/
theorem edge_bound (E : Finset (V × V × V)) [ExplicitDisjoint E] :
    E.card ≤ (Fintype.card V)^2 := by
  classical
  have inj : Set.InjOn (fun e : V × V × V => e.2) E := by
    rintro ⟨a,b,c⟩ he ⟨a',b',c'⟩ hf eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [ExplicitDisjoint.inj₀ he hf]
  simpa [pow_two] using (card_le_card_of_injOn (fun e : V × V × V => e.2)
    (t := (univ : Finset (V × V))) (fun _ _ => mem_univ _) inj)

/-- There are linearly many eligible centers, each retaining a quadratic
number of original rim edges. -/
theorem many_pins (E : Finset (V × V × V)) [ExplicitDisjoint E] [Nonempty V]
    (δ : ℝ) (hd : 0 < δ) (dense : δ*(Fintype.card V : ℝ)^2 ≤ E.card) :
    let γ := 27*triangleRemovalBound (δ/9)/2
    γ*Fintype.card V ≤ ((univ.filter fun x : V =>
      γ*(Fintype.card V : ℝ)^2 ≤ (rim E x).card).card : ℝ) := by
  classical
  intro γ
  let n : ℝ := Fintype.card V
  let good := univ.filter fun x : V => γ*n^2 ≤ (rim E x).card
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hg : 0 ≤ γ := by dsimp [γ]; positivity
  have bound (x : V) : ((rim E x).card : ℝ) ≤ (if x ∈ good then n^2 else 0) + γ*n^2 := by
    by_cases h : x ∈ good
    · rw [if_pos h]
      have small : ((rim E x).card : ℝ) ≤ n^2 := by
        dsimp [n]
        exact_mod_cast (show (rim E x).card ≤ _ from (card_le_card (filter_subset ..)).trans (edge_bound E))
      linarith [mul_nonneg hg (sq_nonneg n)]
    · rw [if_neg h,zero_add]
      exact le_of_not_ge (fun hc => h (mem_filter.mpr ⟨mem_univ _,hc⟩))
  have total := total_rims E δ dense
  have sum := sum_le_sum (s := (univ : Finset V)) (fun x _ => bound x)
  rw [sum_add_distrib] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul] at sum
  have s : (∑ x : V, if x ∈ good then n^2 else 0) = good.card * n^2 := by simp
  rw [s] at sum
  change 27*triangleRemovalBound (δ/9)*n^3 ≤ _ at total
  change _ ≤ good.card*n^2+n*(γ*n^2) at sum
  change γ*n ≤ good.card
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
  dsimp [γ] at *
  linarith only [total,sum]

end PinnedTriples
#print axioms PinnedTriples.many_pins
