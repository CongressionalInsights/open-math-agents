import ReferenceTimes

/-!
# A short list for an interval on any test line
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open Zone (Wires)
open Belt (dist triangle)
open scoped symmDiff
variable {α : Type} {f : Wires α} {S A B X Y W : Finset α} {s t u : ℝ} {d m R : ℕ}

lemma code_lipschitz (f : Wires α) (S A B : Finset α) :
    f.code S A ≤ f.code S B + 2*dist A B := by
  have u : f.pos A ⊆ f.pos B ∪ A ∆ B := by
    intro p e
    obtain ⟨l,r⟩ := mem_filter.mp e
    by_cases k : p ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨k,r⟩)
    exact mem_union_right _ (mem_symmDiff.mpr (.inl ⟨l,k⟩))
  have v : f.neg B ⊆ f.neg A ∪ A ∆ B := by
    intro p e
    obtain ⟨l,r⟩ := mem_filter.mp e
    by_cases k : p ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨k,r⟩)
    exact mem_union_right _ (mem_symmDiff.mpr (.inr ⟨l,k⟩))
  have a : (f.pos A).card ≤ (f.pos B).card + dist A B :=
    (card_le_card u).trans (card_union_le ..)
  have b : (f.neg B).card ≤ (f.neg A).card + dist A B :=
    (card_le_card v).trans (card_union_le ..)
  unfold Zone.Wires.code
  omega

lemma close_shift (f : Wires α) (S : Finset α) (dp : 0 < d)
    (x : m ≤ f.code S (f.act S s)) (y : m ≤ f.code S (f.act S t))
    (e : (f.code S (f.act S s)-m)/d = (f.code S (f.act S t)-m)/d) :
    dist (f.act S s) (f.act S t) ≤ d := by
  have l := Belt.close_bin e dp
  have r := Belt.close_bin e.symm dp
  rcases le_total s t with a|a
  · have b := Belt.code_gap f S a
    omega
  have b := Belt.code_gap f S a
  rw [Belt.flip]
  omega

theorem short_cover (f : Wires α) (S X : Finset α) (R : ℕ) (dp : 0 < d) :
    ∃ I : Finset ℝ, I.card*d ≤ 4*R+d ∧
      ∀ s, dist (f.act S s) X ≤ R → ∃ t ∈ I, dist (f.act S s) (f.act S t) ≤ d := by
  let m := f.code S X - 2*R
  let key := fun s => (f.code S (f.act S s)-m)/d
  let U := (range (4*R/d+1)).filter fun i => ∃ t, dist (f.act S t) X ≤ R ∧ key t = i
  have possible (i) (e : i ∈ U) := (mem_filter.mp e).2
  choose! g near code using possible
  refine ⟨U.image g,?_,?_⟩
  · have n : (U.image g).card ≤ 4*R/d+1 :=
      card_image_le.trans ((card_filter_le ..).trans_eq (card_range _))
    refine (Nat.mul_le_mul_right _ n).trans ?_
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
  have lower (s) (l : dist (f.act S s) X ≤ R) : m ≤ f.code S (f.act S s) := by
    have z := code_lipschitz f S X (f.act S s)
    rw [Belt.flip] at z
    unfold m
    omega
  intro s r
  have k : f.code S (f.act S s)-m ≤ 4*R := by
    have z := code_lipschitz f S (f.act S s) X
    unfold m
    omega
  have i : key s ∈ U := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right k)),s,r,rfl⟩
  exact ⟨_,mem_image_of_mem _ i,close_shift f S dp (lower s r) (lower _ (near _ i))
    (code _ i).symm⟩

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.code_lipschitz
#print axioms OrchardRoots.Glass.close_shift
#print axioms OrchardRoots.Glass.short_cover
