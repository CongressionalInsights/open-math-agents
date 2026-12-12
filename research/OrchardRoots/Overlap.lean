import Products

/-!
# A dense set of indices joined by many two-step paths
-/
namespace OrchardRoots.Overlap
open Finset
open scoped Classical Pointwise

variable {I X : Type*}

def linked (P : Finset X) (r : I → X → Prop) (B n : ℕ) (i j : I) :=
  n ≤ B * (P.filter fun x => r i x ∧ r j x).card

lemma linked_symm {P : Finset X} {r : I → X → Prop} {B n : ℕ} {i j : I}
    (a : linked P r B n i j) : linked P r B n j i := by
  simpa only [linked,and_comm] using a

def cutoff (C : ℕ) := 32*C^2

noncomputable def badPairs (U : Finset I) (good : I → I → Prop) :=
  ((U ×ˢ U).filter fun z => ¬ good z.1 z.2).card

lemma bad_rows (U : Finset I) (good : I → I → Prop) :
    badPairs U good = ∑ i ∈ U, (U.filter fun j => ¬ good i j).card := by
  simp only [badPairs,card_filter,sum_product]

/-- Choose one pivot with many neighbors, penalizing poorly connected pairs. -/
lemma sample (S : Finset I) (P : Finset X) (r : I → X → Prop) {n C : ℕ}
    (hP : P.Nonempty) (pn : P.card ≤ n)
    (degrees : ∀ i ∈ S, n ≤ C*(P.filter (r i)).card) :
    ∃ U ⊆ S, S.card^2 + cutoff C * badPairs U (linked P r (cutoff C) n) ≤
      2*C*S.card*U.card := by
  let U := fun x => S.filter fun i => r i x
  let good := linked P r (cutoff C) n
  let z := fun (p : I × I) x => r p.1 x ∧ r p.2 x ∧ ¬ good p.1 p.2
  have claim : (∑ x ∈ P, badPairs (U x) good) =
      ∑ p ∈ S ×ˢ S, (P.filter (z p)).card := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ×ˢ S) (t := P) z).symm
    refine sum_congr rfl fun x _ => congrArg card ?_
    ext p
    simp only [U,mem_filter,mem_product,mem_bipartiteBelow,z]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.1.2.1⟩,h.1.1.2,h.1.2.2,h.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2.1⟩,h.2.2.2⟩⟩
  have upper : cutoff C * (∑ x ∈ P, badPairs (U x) good) ≤ S.card^2*n := by
    rw [claim,mul_sum]
    calc
      _ ≤ ∑ _ ∈ S ×ˢ S, n := by
        apply sum_le_sum
        intro p _
        by_cases g : good p.1 p.2
        · simp [z,g]
        have h : cutoff C * (P.filter fun x => r p.1 x ∧ r p.2 x).card < n := lt_of_not_ge g
        refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans h.le
        intro x hx
        obtain ⟨hx,h₁,h₂,_⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,h₁,h₂⟩
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_product,sq]
  have lower : S.card*n ≤ C*∑ x ∈ P, (U x).card := by
    have cnt : (∑ i ∈ S, (P.filter (r i)).card) = ∑ x ∈ P, (U x).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := P) r
    rw [← cnt,mul_sum]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum degrees
  have total : (∑ x ∈ P, (S.card^2 + cutoff C * badPairs (U x) good)) ≤
      ∑ x ∈ P, 2*C*S.card*(U x).card := by
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,← mul_sum]
    calc
      _ ≤ n*S.card^2 + S.card^2*n := Nat.add_le_add (Nat.mul_le_mul_right _ pn) upper
      _ = (2*S.card)*(S.card*n) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ lower).trans_eq (by ring)
  obtain ⟨x,_,e⟩ := exists_le_of_sum_le hP total
  exact ⟨U x,filter_subset ..,e⟩

lemma trim (S U : Finset I) (good : I → I → Prop) {C : ℕ} (hc : 0 < C)
    (hs : S.Nonempty) (sub : U ⊆ S)
    (h : S.card^2 + cutoff C * badPairs U good ≤ 2*C*S.card*U.card) :
    ∃ A ⊆ S, S.card ≤ 4*C*A.card ∧
      ∀ a ∈ A, ∀ b ∈ A, S.card ≤ 4*C*(S.filter fun i => good a i ∧ good b i).card := by
  let m := S.card
  let d := fun i => (U.filter fun j => ¬ good i j).card
  let A := U.filter fun i => 8*C*d i ≤ m
  have hm : 0 < m := hs.card_pos
  have hu : m ≤ 2*C*U.card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (show m*m = S.card^2 from (sq _).symm).trans_le
      (((Nat.le_add_right _ _).trans h).trans_eq (by dsimp [m]; ring))
  have hb : 16*C*badPairs U good ≤ m*U.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2*C) _ (by positivity)
    calc
      _ = cutoff C*badPairs U good := by unfold cutoff; ring
      _ ≤ 2*C*S.card*U.card := (Nat.le_add_left _ _).trans h
      _ = _ := by rw [mul_assoc]
  have half : U.card ≤ 2*A.card := by
    let X := U.filter fun i => ¬ 8*C*d i ≤ m
    have xu : A.card+X.card = U.card := card_filter_add_card_filter_not ..
    have loss : 2*X.card ≤ U.card := by
      apply Nat.le_of_mul_le_mul_left _ hm
      have b : (∑ i ∈ X, m) ≤ ∑ i ∈ X, 8*C*d i := by
        exact sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at b
      have le : (∑ i ∈ X, d i) ≤ badPairs U good := by
        rw [bad_rows]
        exact sum_le_sum_of_subset (filter_subset ..)
      calc
        _ = 2*(X.card*m) := by ring
        _ ≤ 2*(8*C*badPairs U good) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ le))
        _ = 16*C*badPairs U good := by ring
        _ ≤ _ := hb
    omega
  refine ⟨A,Subset.trans (filter_subset ..) sub,
    (hu.trans (Nat.mul_le_mul_left _ half)).trans_eq (by ring),?_⟩
  intro a ha b hbb
  have da : 8*C*d a ≤ m := (mem_filter.mp ha).2
  have db : 8*C*d b ≤ m := (mem_filter.mp hbb).2
  let I' := S.filter fun i => good a i ∧ good b i
  have incl : U ⊆ I' ∪ (U.filter fun j => ¬good a j) ∪ (U.filter fun j => ¬good b j) := by
    intro i hi
    by_cases x : good b i
    · apply mem_union_left
      by_cases y : good a i
      · exact mem_union_left _ (mem_filter.mpr ⟨sub hi,y,x⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,y⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,x⟩)
  have up : U.card ≤ I'.card + d a + d b :=
    (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  change m ≤ 4*C*I'.card
  have w := hu.trans (Nat.mul_le_mul_left _ up)
  nlinarith only [da,db,w]

theorem select (S : Finset I) (P : Finset X) (r : I → X → Prop) {n C : ℕ} (hc : 0 < C)
    (hs : S.Nonempty) (hP : P.Nonempty) (pn : P.card ≤ n)
    (degrees : ∀ i ∈ S, n ≤ C*(P.filter (r i)).card) :
    ∃ A ⊆ S, S.card ≤ 4*C*A.card ∧ ∀ a ∈ A, ∀ b ∈ A,
      S.card ≤ 4*C*(S.filter fun i =>
        linked P r (cutoff C) n a i ∧ linked P r (cutoff C) n b i).card := by
  obtain ⟨U,sub,h⟩ := sample S P r hP pn degrees
  exact trim S U _ hc hs sub h
end OrchardRoots.Overlap
