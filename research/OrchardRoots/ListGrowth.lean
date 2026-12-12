import LargeLists

/-!
# Uniform lists for arbitrary families, including infinite families
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {V I Y X : Type} {D : Finset I} {A : Finset V} {a : I → Y} {F : V → Y → X}
  {C m B d : ℕ}

def shortList (d : ℕ) (F : V → Y → X) (A : Finset V) (y : Y) : Finset X :=
  if (valuesAt F A y).card ≤ d then valuesAt F A y else ∅

def gain (d : ℕ) (a : I → Y) (F : V → Y → X) (D : Finset I) (A : Finset V) :=
  ∑ i ∈ D, min (d+1) (valuesAt F A (a i)).card

lemma gain_step (d : ℕ) (v : V) (a : I → Y) (F : V → Y → X) (D : Finset I) (A : Finset V) :
    gain d a F D A + (D.filter (fun i => F v (a i) ∉ shortList d F A (a i))).card ≤
      gain d a F D (insert v A) +
      (D.filter (fun i => d+1 ≤ (valuesAt F A (a i)).card)).card := by
  unfold gain
  rw [card_filter,card_filter,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have eq : valuesAt F (insert v A) (a i) = insert (F v (a i)) (valuesAt F A (a i)) :=
    image_insert ..
  rw [eq]
  have ge := card_le_card (subset_insert (F v (a i)) (valuesAt F A (a i)))
  by_cases big : d + 1 ≤ (valuesAt F A (a i)).card
  · rw [if_pos big]
    split <;> omega
  rw [if_neg big,shortList,if_pos (show (valuesAt F A (a i)).card ≤ d by omega)]
  split
  · rename_i h
    rw [card_insert_of_notMem h]
    omega
  omega

/-- A single list at each label works simultaneously for every placement.
The set of exceptions is allowed to depend on the placement. -/
theorem uniform_lists (d C B : ℕ) (a : I → Y) (F : V → Y → X)
    (small : D.card ≤ B) (bp : 0 < B)
    (h : ∀ w : Fin (d+1) → V,
      2*C*(2*C*(d+1)+1)^(d+1)*(D.filter (separatedAt a F w)).card ≤ B) :
    ∃ R : Y → Finset X, (∀ y, (R y).card ≤ d) ∧
      ∀ v : V, C*(D.filter (fun i => F v (a i) ∉ R (a i))).card < B := by
  let m := 2*C*(d+1)+1
  by_contra! no
  have grow : ∀ t : ℕ, t ≤ m → ∃ A : Finset V, A.card ≤ t ∧ t*B ≤ 2*C*gain d a F D A := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨∅,by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨A,size,g⟩ := ih (by omega)
      obtain ⟨v,fail⟩ := no (shortList d F A) (by
        intro y
        unfold shortList
        split
        · assumption
        simp)
      have exc := large_lists (m := m) (size.trans (show t ≤ m by omega)) (by omega) h
      have step := Nat.mul_le_mul_left (2*C) (gain_step d v a F D A)
      rw [mul_add,mul_add,mul_assoc 2 C ((D.filter _).card)] at step
      refine ⟨insert v A,(card_insert_le ..).trans (by omega),?_⟩
      rw [Nat.succ_mul]
      omega
  obtain ⟨A,_,e⟩ := grow m le_rfl
  have top : gain d a F D A ≤ (d+1)*B := by
    calc
      _ ≤ ∑ _ ∈ D, (d+1) := sum_le_sum fun _ _ => min_le_left _ _
      _ ≤ _ := by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ small
  have := e.trans (Nat.mul_le_mul_left _ top)
  dsimp [m] at this
  rw [add_mul,one_mul,←mul_assoc] at this
  omega

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.uniform_lists
