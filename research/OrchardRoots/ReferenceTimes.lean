import RegionPaths
import ZonePairs
import ZoneSupport

/-!
# Representatives on the reference line with a controlled sign change
-/

namespace OrchardRoots.Belt
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}


lemma code_gap (f : Wires α) (A : Finset α) (l : s ≤ t) :
    dist (f.act A s) (f.act A t) + f.code A (f.act A s) ≤ f.code A (f.act A t) := by
  let B := f.act A s
  let C := f.act A t
  have p : f.pos B ⊆ f.pos C := f.pos_inc A l
  have q : f.neg C ⊆ f.neg B := f.neg_dec A l
  have sub : (B ∆ C) ⊆ (f.pos C \ f.pos B) ∪ (f.neg B \ f.neg C) := by
    intro x i
    rcases mem_symmDiff.mp i with ⟨a,b⟩|⟨a,b⟩
    · rcases mem_union.mp ((f.parts B).symm ▸ a : x ∈ f.pos B ∪ f.neg B) with j|j
      · exact (b (mem_filter.mp (p j)).1).elim
      exact mem_union_right _ (mem_sdiff.mpr ⟨j,fun e => b (mem_filter.mp e).1⟩)
    rcases mem_union.mp ((f.parts C).symm ▸ a : x ∈ f.pos C ∪ f.neg C) with j|j
    · exact mem_union_left _ (mem_sdiff.mpr ⟨j,fun e => b (mem_filter.mp e).1⟩)
    exact (b (mem_filter.mp (q j)).1).elim
  have e : dist B C ≤ (f.pos C \ f.pos B).card + (f.neg B \ f.neg C).card :=
    (card_le_card sub).trans (card_union_le ..)
  have e₁ := card_sdiff_add_card_eq_card p
  have e₂ := card_sdiff_add_card_eq_card q
  have n : (f.neg B).card ≤ A.card := card_le_card ((filter_subset ..).trans
    (show B ⊆ A from filter_subset ..))
  change dist B C + f.code A B ≤ f.code A C
  unfold Wires.code
  omega

lemma close_bin (i : m/d = n/d) (p : 0 < d) : m ≤ n + d := by
  have a : m < (n/d + 1)*d := (Nat.div_lt_iff_lt_mul p).mp (i ▸ Nat.lt_succ_self (m/d))
  rw [add_mul,one_mul] at a
  exact a.le.trans (Nat.add_le_add (Nat.div_mul_le_self n d) le_rfl)

def bucket (f : Wires α) (A : Finset α) (d : ℕ) (s : ℝ) :=
  f.code A (f.act A s) / d

lemma same_bucket (p : 0 < d) (e : bucket f A d s = bucket f A d t) :
    dist (f.act A s) (f.act A t) ≤ d := by
  rcases le_total s t with j|j
  · have k := close_bin e.symm p
    have u := code_gap f A j
    omega
  have k := close_bin e p
  have u := code_gap f A j
  rw [flip]
  omega

theorem representatives (f : Wires α) (A : Finset α) (p : 0 < d) :
    ∃ I : Finset ℝ, I.card*d ≤ 2*A.card+d ∧
      ∀ s, ∃ t ∈ I, dist (f.act A s) (f.act A t) ≤ d := by
  let R := (range (2*A.card/d+1)).filter fun i => ∃ t, bucket f A d t = i
  have q (i) (e : i ∈ R) := (mem_filter.mp e).2
  choose! w ok using q
  refine ⟨R.image w,?_,?_⟩
  · have n : (R.image w).card ≤ 2*A.card/d+1 :=
      card_image_le.trans ((card_filter_le ..).trans_eq (card_range _))
    refine (Nat.mul_le_mul_right _ n).trans ?_
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
  intro s
  have bound : f.code A (f.act A s) ≤ 2*A.card := by
    have b : (f.pos (f.act A s)).card ≤ A.card :=
      card_le_card ((filter_subset ..).trans (filter_subset ..))
    unfold Wires.code; omega
  have i : bucket f A d s ∈ R :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right bound)),s,rfl⟩
  exact ⟨_,mem_image_of_mem _ i,same_bucket p (ok _ i).symm⟩

end
end OrchardRoots.Belt

#print axioms OrchardRoots.Belt.code_gap
#print axioms OrchardRoots.Belt.representatives
