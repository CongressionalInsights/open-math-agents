import RichMaps

/-!
# Few equal labels when coincidences define homotheties

A label in two lists must certify a hit of a specified homothety.
For a fixed list, only linearly many other lists may have a common label,
and distinct such lists must give distinct homotheties.
-/

namespace OrchardRoots.Homot
open Finset Products
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma mem_hits {P Q : Finset V} {g : Homot V} {x : V} :
    x ∈ hits P Q g ↔ x ∈ P ∧ g.atPoint x ∈ Q := mem_filter

/-- Uniformly few matches from any linear-sized set of homotheties. -/
theorem incidence_sparse (k B C : ℕ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ P Q : Finset V, P.card ≤ n → Q.card ≤ n →
      Capped P k → Capped Q k → ∀ S : Finset (Homot V), S.card ≤ B*n →
      C * (∑ g ∈ S, (hits P Q g).card) < n^2 := by
  let F := 2*C*(B+1)
  obtain ⟨N,hN⟩ := rich_sparse (V:=V) k F (2*C) (by unfold F; positivity)
  refine ⟨N+1,?_⟩
  intro n hn P Q pn qn cp cq S sn
  let A := S.filter (Rich P Q n F)
  have small : 2*C*A.card < n :=
    hN n (by omega) P Q pn qn cp cq A (fun _ h => (mem_filter.mp h).2)
  have bounded : F*(∑ g ∈ S, (hits P Q g).card) ≤ S.card*n + A.card*(F*n) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ g ∈ S, (n + if Rich P Q n F g then F*n else 0) := by
        apply sum_le_sum
        intro g _
        split
        · exact le_add_left (Nat.mul_le_mul_left _ ((card_filter_le ..).trans pn))
        · rename_i h
          rw [add_zero]
          exact (lt_of_not_ge h).le
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [A]
  have pos : 0 < n := by omega
  have dbl : 2*C*(∑ g ∈ S, (hits P Q g).card) < 2*n^2 := by
    apply lt_of_mul_lt_mul_left (a := B+1) _ (by positivity)
    calc
      _ = F*(∑ g ∈ S, (hits P Q g).card) := by unfold F; ring
      _ ≤ _ := bounded
      _ ≤ B*n*n + A.card*(F*n) := Nat.add_le_add_right (Nat.mul_le_mul_right _ sn) _
      _ = B*n*n + (2*C*A.card)*((B+1)*n) := by unfold F; ring
      _ < B*n*n + n*((B+1)*n) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right small (by positivity)) _
      _ ≤ _ := by nlinarith [sq_nonneg (n:ℤ)]
  rw [mul_assoc] at dbl
  exact lt_of_mul_lt_mul_left dbl (by decide)

/-- Count shared labels by the maps they force. The target sets and the
labels may vary with n. -/
theorem list_sparse {I Z : Type*} [DecidableEq Z] (k B M C : ℕ) (hm : 0 < M) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Finset V) (S : Finset I) (U : Finset Z) (p : I → Finset Z),
      P.card ≤ n → Capped P k → S.card ≤ n^2 → U.card ≤ M*n^2 →
      (∀ i ∈ S, p i ⊆ U) →
      (∀ i ∈ S, ∃ (T : Finset I) (g : I → Homot V), T.card ≤ B*n ∧ Set.InjOn g (↑T) ∧
        ∀ j ∈ S, (p i ∩ p j).Nonempty → j ∈ T ∧
          (p i ∩ p j).card ≤ (hits P P (g j)).card) →
      C * (∑ i ∈ S, (p i).card) < n^3 := by
  obtain ⟨N,hN⟩ := incidence_sparse (V := V) k B (C^2*M) (by positivity)
  refine ⟨N+1,?_⟩
  intro n hn P S U p pn cap sn un sub geom
  have pos : 0 < n := by omega
  let w := fun i j => (p i ∩ p j).card
  have row (i : I) (hi : i ∈ S) : C^2*M*(∑ j ∈ S, w i j) < n^2 := by
    obtain ⟨T,g,tb,inj,h⟩ := geom i hi
    have hit := hN n (by omega) P P pn pn cap cap (T.image g) (card_image_le.trans tb)
    rw [sum_image inj] at hit
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hit
    have le : (∑ j ∈ S, w i j) = ∑ j ∈ S.filter (fun j => (p i ∩ p j).Nonempty), w i j := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split
      · rfl
      · rename_i hj
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hj)
    rw [le]
    refine le_trans (sum_le_sum (g := fun j => (hits P P (g j)).card)
      (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).2)) ?_
    exact sum_le_sum_of_subset (fun j hj => (h j (mem_filter.mp hj).1 (mem_filter.mp hj).2).1)
  have all : C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j) < n^4 := by
    rcases S.eq_empty_or_nonempty with e|ne
    · simp [e]; positivity
    rw [mul_sum]
    calc
      _ < ∑ _ ∈ S, n^2 := sum_lt_sum_of_nonempty ne row
      _ = S.card*n^2 := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ n^2*n^2 := Nat.mul_le_mul_right _ sn
      _ = _ := by ring
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*(∑ i ∈ S, (p i).card)^2 := mul_pow ..
    _ ≤ C^2*((M*n^2)*(∑ i ∈ S, ∑ j ∈ S, w i j)) :=
      Nat.mul_le_mul_left _ ((overlap_sq S U p sub).trans (Nat.mul_le_mul_right _ un))
    _ = n^2*(C^2*M*(∑ i ∈ S, ∑ j ∈ S, w i j)) := by ring
    _ < n^2*n^4 := Nat.mul_lt_mul_of_pos_left all (by positivity)
    _ = _ := by ring

end OrchardRoots.Homot
