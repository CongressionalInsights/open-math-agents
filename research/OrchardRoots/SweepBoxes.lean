import SweepLoad

/-!
# One partition valid for every simultaneous event in a sweep
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

variable {P : Type} {A : Finset P} {f : ℕ → P → ℝ} {m b k n i j : ℕ}

abbrev Box := ℕ × ℕ

def box (A : Finset P) (f : ℕ → P → ℝ) (m i : ℕ) (p : P) : Box :=
  let a := rank A f i p / m
  (a,tag A f m a i)

def boxes (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) : Finset Box :=
  (range (A.card/m+1)).biUnion (fun b => (range (tag A f m b n + 1)).image (Prod.mk b))

lemma used {p : P} (h : i ≤ n) : box A f m i p ∈ boxes A f m n := by
  let a := rank A f i p / m
  refine mem_biUnion.mpr ⟨a,mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (rank_le A f i p))),mem_image.mpr ⟨tag A f m a i,?_,rfl⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (clock_mono A f m a h)))

theorem boxes_le (mp : 0 < m) (ma : m ≤ A.card) (s : Once f) (n : ℕ) :
    (boxes A f m n).card * m^2 ≤ 5*A.card^2 := by
  let B := range (A.card/m+1)
  have h : (boxes A f m n).card ≤ ∑ b ∈ B, (tag A f m b n + 1) := by
    refine card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le.trans
      (le_of_eq (card_range _))))
  have div : (∑ b ∈ B, tag A f m b n) * m^2 ≤ 3*A.card^2 := by
    rw [mul_comm,mul_sum]
    exact (sum_le_sum (fun b _ => Nat.mul_div_le (clock A f m b n) (m^2))).trans
      (clocks_le mp s A B n)
  have sz : B.card * m ≤ 2*A.card := by
    unfold B
    rw [card_range,add_mul,one_mul,mul_comm _ m]
    have := Nat.mul_div_le A.card m
    omega
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,add_mul]
  have extra : B.card*m^2 ≤ 2*A.card^2 := by
    rw [sq,sq,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul sz ma
  omega

def pool (A : Finset P) (f : ℕ → P → ℝ) (m n : ℕ) (x : Box) : Finset P :=
  A.filter fun p => ∃ i, i ≤ n ∧ box A f m i p = x

lemma pool_le (cap : Limited A f k) (mp : 0 < m) (n : ℕ) (x : Box) :
    (pool A f m n x).card ≤ (3*k+1)*m := by
  have use (p : P) (h : p ∈ pool A f m n x) : ∃ i, box A f m i p = x := by
    obtain ⟨i,_,e⟩ := (mem_filter.mp h).2
    exact ⟨i,e⟩
  choose! t eq using use
  have l (p : P) (h : p ∈ pool A f m n x) : rank A f (t p) p / m = x.1 :=
    congrArg Prod.fst (eq p h)
  have r (p : P) (h : p ∈ pool A f m n x) : tag A f m x.1 (t p) = x.2 := by
    rw [← l p h]
    exact congrArg Prod.snd (eq p h)
  exact distinct_labels cap mp x.1 _ (filter_subset ..) t l fun p u q v => (r p u).trans (r q v).symm

structure Cover {I : Type} (A : Finset P) (S : Finset I) (H : I → Finset P)
    (k m : ℕ) where
  index : I → Box
  sets : Box → Finset P
  number : (S.image index).card * m^2 ≤ 5*A.card^2
  inside : ∀ b, sets b ⊆ A
  size : ∀ b, (sets b).card ≤ (3*k+1)*m
  all : ∀ a ∈ S, H a ⊆ sets (index a)

theorem together {I : Type} {S : Finset I} {H : I → Finset P}
    (cap : Limited A f k) (s : Once f) (mp : 0 < m) (ma : m ≤ A.card)
    (good : ∀ a ∈ S, H a ⊆ A ∧ ∃ i, i ≤ n ∧ ∃ p, ∀ q ∈ H a, f i q = f i p)
    [Nonempty P] : Nonempty (Cover A S H k m) := by
  have sel (a : I) (ha : a ∈ S) := (good a ha).2
  choose! i le p eq using sel
  let u := fun a => box A f m (i a) (p a)
  refine ⟨u,pool A f m n,?_,fun _ => filter_subset ..,pool_le cap mp n,?_⟩
  · have sub : S.image u ⊆ boxes A f m n :=
      image_subset_iff.mpr fun _ h => used (le _ h)
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans (boxes_le mp ma s n)
  intro a h q hq
  refine mem_filter.mpr ⟨(good a h).1 hq,i a,le a h,?_⟩
  unfold u box
  rw [same_level (eq a h q hq)]

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.boxes_le
#print axioms OrchardRoots.Sweep.pool_le
#print axioms OrchardRoots.Sweep.together
