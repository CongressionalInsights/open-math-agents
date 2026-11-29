import Rim

/-! Two distinct pins can share quadratically many of the same original
opposite lines. The diagonal must be paid for before choosing the pair. -/
namespace PinnedTriples
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

private theorem intersection_budget {V I : Type*} [Fintype V] [DecidableEq I]
    (E : Finset I) (R : V → Finset I) (sub : ∀ x, R x ⊆ E) (K : ℝ) (nonneg : 0 ≤ K)
    (small : ∀ x y, x ≠ y → ((R x ∩ R y).card : ℝ) ≤ K) :
    (∑ x : V, ((R x).card : ℝ))^2 ≤
      E.card * ((Fintype.card V : ℝ)*E.card + (Fintype.card V : ℝ)^2*K) := by
  classical
  let owners (e : I) := univ.filter fun x : V => e ∈ R x
  have cnt := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V)) (t := E)
    (fun x e => e ∈ R x)
  change (∑ x : V, (E.filter fun e => e ∈ R x).card) = ∑ e ∈ E, (owners e).card at cnt
  have fil (x : V) : E.filter (fun e => e ∈ R x) = R x := by ext e; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub x h,h⟩⟩
  simp only [fil] at cnt
  have overlap (x y : V) : E.filter (fun e => x ∈ owners e ∧ y ∈ owners e) = R x ∩ R y := by
    ext e
    simp only [owners,mem_filter,mem_univ,true_and,mem_inter]
    exact ⟨And.right,fun h => ⟨sub x h.1,h⟩⟩
  have sq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := (univ : Finset (V × V)))
    (fun e p => p.1 ∈ owners e ∧ p.2 ∈ owners e)
  have prod (e : I) : univ.filter (fun p : V × V => p.1 ∈ owners e ∧ p.2 ∈ owners e) =
      owners e ×ˢ owners e := by ext; simp
  change (∑ e ∈ E, (univ.filter fun p : V × V => p.1 ∈ owners e ∧ p.2 ∈ owners e).card) =
    ∑ p : V × V, (E.filter fun e => p.1 ∈ owners e ∧ p.2 ∈ owners e).card at sq
  simp only [prod,overlap,card_product,← pow_two] at sq
  have cs : (∑ e ∈ E, (owners e).card)^2 ≤ E.card * ∑ e ∈ E, (owners e).card^2 := by
    simpa only [mul_one,one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id] using
      sum_mul_sq_le_sq_mul_sq (R:=ℕ) E (fun _ => 1) (fun e => (owners e).card)
  rw [← cnt,sq] at cs
  have cs' : (∑ x : V, ((R x).card : ℝ))^2 ≤ E.card * ∑ p : V × V, ((R p.1 ∩ R p.2).card : ℝ) := by
    exact_mod_cast cs
  apply cs'.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fintype.sum_prod_type]
  have cell (x y : V) : ((R x ∩ R y).card : ℝ) ≤ (if x=y then (E.card : ℝ) else 0) + K := by
    by_cases h : x=y
    · subst y
      simp only [inter_self,if_true]
      have cc : ((R x).card : ℝ) ≤ E.card := by exact_mod_cast card_le_card (sub x)
      linarith
    · simpa [h] using small x y h
  apply (sum_le_sum (fun x _ => sum_le_sum (fun y _ => cell x y))).trans
  simp [sum_add_distrib]
  ring_nf
  rfl

theorem two_pins {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (E : Finset (V × V × V)) [ExplicitDisjoint E] (δ : ℝ) (hd : 0 < δ)
    (dense : δ*(Fintype.card V : ℝ)^2 ≤ E.card) :
    let a := 27*triangleRemovalBound (δ/9)
    2 < a^2 * Fintype.card V →
      ∃ x y : V, x ≠ y ∧ a^2/2*(Fintype.card V : ℝ)^2 ≤ ((rim E x ∩ rim E y).card : ℝ) := by
  classical
  intro a large
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have ha : 0 < a := by dsimp [a]; positivity
  by_contra! bad
  have bd := intersection_budget E (rim E) (fun _ => filter_subset ..) (a^2/2*n^2)
    (by positivity) (fun x y ne => (bad x y ne).le)
  have orig : (E.card : ℝ) ≤ n^2 := by dsimp [n]; exact_mod_cast edge_bound E
  have base := total_rims E δ dense
  change a*n^3 ≤ _ at base
  change _ ≤ E.card*(n*E.card+n^2*(a^2/2*n^2)) at bd
  have b₁ := pow_le_pow_left₀ (show 0 ≤ a*n^3 by positivity) base 2
  have b₂ : (E.card : ℝ)*(n*E.card+n^2*(a^2/2*n^2)) ≤ n^2*(n*n^2+n^2*(a^2/2*n^2)) := by gcongr
  change 2 < a^2*n at large
  have gap := mul_lt_mul_of_pos_right large (show 0 < n^5 by positivity)
  nlinarith only [b₁.trans (bd.trans b₂),gap]

end PinnedTriples
#print axioms PinnedTriples.two_pins
