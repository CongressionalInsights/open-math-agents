import RoofContacts

/-!
# Closing both unbounded ends and splitting a finite list at a time
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}

variable {a c e : Ray} {O R : Finset Ray} {f : α → Ray} {x y : β → ℝ}


lemma top_exists (T : Finset β) (x : β → ℝ) : ∃ h, ∀ i ∈ T, x i < h := by
  rcases T.eq_empty_or_nonempty with e|e
  · exact ⟨0,by simp [e]⟩
  obtain ⟨j,d,b⟩ := exists_max_image T x e
  exact ⟨x j + 1,fun i k => lt_of_le_of_lt (b i k) (by linarith)⟩

lemma lift_exists (T : Finset β) (x y : β → ℝ) (w : ℝ) :
    ∃ r : Ray, r.1 = w ∧ ∀ i ∈ T, y i < read r (x i) := by
  obtain ⟨a,u⟩ := top_exists T (fun i => y i-x i*w)
  exact ⟨(w,a),rfl,fun i e => by simpa only [sub_lt_iff_lt_add,read] using u i e⟩

lemma close_roof (O : Finset Ray) (A : Finset α) (T : Finset β) (f : α → Ray)
    (below : ∀ i ∈ T, under O (x i) (y i)) :
    ∃ R : Finset Ray, O ⊆ R ∧ R.Nonempty ∧ (∀ p ∈ A, bordered R (f p)) ∧
      ∀ i ∈ T, under R (x i) (y i) := by
  obtain ⟨a,l⟩ := top_exists A (fun p => (f p).1)
  obtain ⟨b,r⟩ := top_exists A (fun p => -(f p).1)
  obtain ⟨c,w,h⟩ := lift_exists T x y a
  obtain ⟨q,g,z⟩ := lift_exists T x y (-b)
  let R := insert c (insert q O)
  refine ⟨R,fun p e => mem_insert_of_mem (mem_insert_of_mem e),⟨_,mem_insert_self ..⟩,?_,?_⟩
  · intro p k
    exact ⟨⟨c,mem_insert_self ..,(l p k).trans_eq w.symm⟩,
      ⟨q,mem_insert_of_mem (mem_insert_self ..),by rw [g];linarith [r p k]⟩⟩
  intro i e s d
  rcases mem_insert.mp d with rfl|d
  · exact h i e
  rcases mem_insert.mp d with rfl|d
  · exact z i e
  exact below i e _ d

def Splits (T : Finset β) (x y : β → ℝ) (t : ℝ) (a : Ray) :=
  ∀ i ∈ T, (x i < t → read a (x i) < y i) ∧ (t < x i → y i < read a (x i))

lemma split_exists (T : Finset β) (x y : β → ℝ) (t : ℝ) :
    ∃ a, Splits T x y t a := by
  obtain ⟨w,h⟩ := top_exists T (fun i => (y i)/(x i-t))
  refine ⟨(w,-t*w),?_⟩
  intro i e
  simp only [read]
  constructor
  · intro b
    linarith only [(div_lt_iff_of_neg (sub_neg.mpr b)).mp (h i e)]
  intro b
  linarith only [(div_lt_iff₀ (sub_pos.mpr b)).mp (h i e)]

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.close_roof
#print axioms OrchardRoots.Roof.split_exists
