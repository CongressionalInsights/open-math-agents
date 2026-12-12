import SevenPlacements

/-!
# Counting large lists in a finite sample of placements
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {V I Y X : Type} {D : Finset I} {A : Finset V} {a : I → Y} {F : V → Y → X}
  {C m B d : ℕ}

def valuesAt (F : V → Y → X) (A : Finset V) (y : Y) : Finset X :=
  A.image fun v => F v y

def separatedAt (a : I → Y) (F : V → Y → X) (w : Fin d → V) (i : I) : Prop :=
  Function.Injective fun j => F (w j) (a i)

lemma pick_values {i : I} (many : d ≤ (valuesAt F A (a i)).card) :
    ∃ w : Fin d → ↥A, separatedAt a F (fun j => (w j).val) i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card ↥(valuesAt F A (a i)) by simpa using many)
  have pre : ∀ j : Fin d, ∃ v : ↥A, F v.val (a i) = (e j).val := by
    intro j
    obtain ⟨v,hv,h⟩ := mem_image.mp (e j).property
    exact ⟨⟨v,hv⟩,h⟩
  choose w hw using pre
  refine ⟨w,?_⟩
  intro j k h
  exact e.injective (Subtype.ext ((hw j).symm.trans (h.trans (hw k))))

lemma large_lists (size : A.card ≤ m) (pos : 0 < m)
    (h : ∀ w : Fin d → V, C*m^d*(D.filter (separatedAt a F w)).card ≤ B) :
    C*(D.filter (fun i => d ≤ (valuesAt F A (a i)).card)).card ≤ B := by
  let W := (univ : Finset (Fin d → ↥A))
  let U := fun w : Fin d → ↥A => D.filter (separatedAt a F (fun j => (w j).val))
  have sub : (D.filter (fun i => d ≤ (valuesAt F A (a i)).card)) ⊆ W.biUnion U := by
    intro i hi
    obtain ⟨hd,hm⟩ := mem_filter.mp hi
    obtain ⟨w,hw⟩ := pick_values hm
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨hd,hw⟩⟩
  have bound : W.card ≤ m^d := by
    simpa [W,Fintype.card_fun] using Nat.pow_le_pow_left size d
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos d)
  rw [←mul_assoc,mul_comm (m^d) C]
  calc
    _ ≤ C*m^d * ∑ w ∈ W, (U w).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ W, B := by
      rw [mul_sum]
      exact sum_le_sum fun w _ => h fun j => (w j).val
    _ ≤ m^d*B := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right B bound

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.large_lists
