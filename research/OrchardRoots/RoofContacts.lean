import RoofLines

/-!
# A finite interval for each wire below a lower envelope
-/

namespace OrchardRoots.Roof
open Finset
open scoped Classical
noncomputable section


variable {α β : Type} {A B : Finset α} {T U V : Finset β}
  {p q z : α} {i j : β} {k m n d b D M J K : ℕ} {s t u v w h : ℝ}

variable {a c e : Ray} {O R : Finset Ray} {f : α → Ray} {x y : β → ℝ}


def under (R : Finset Ray) (t w : ℝ) := ∀ r ∈ R, w < read r t

def edge (R : Finset Ray) (a : Ray) (t : ℝ) :=
  (∀ r ∈ R, read a t ≤ read r t) ∧ ∃ r ∈ R, read a t = read r t

def meet (a c : Ray) : ℝ := (c.2-a.2)/(a.1-c.1)

lemma meet_eq (a c : Ray) (n : a.1 ≠ c.1) : read a (meet a c) = read c (meet a c) := by
  have e : meet a c * (a.1-c.1) = c.2-a.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr n)
  unfold read
  linear_combination e

lemma plus (l : a.1 < c.1) (s : ℝ) :
    read a s ≤ read c s ↔ meet a c ≤ s := by
  rw [meet,div_le_iff_of_neg (sub_neg.mpr l)]
  unfold read
  constructor <;> intro h <;> linarith

lemma plus_lt (l : a.1 < c.1) (s : ℝ) :
    read a s < read c s ↔ meet a c < s := by
  rw [meet,div_lt_iff_of_neg (sub_neg.mpr l)]
  unfold read
  constructor <;> intro h <;> linarith

lemma minus (l : c.1 < a.1) (s : ℝ) :
    read a s ≤ read c s ↔ s ≤ meet a c := by
  rw [meet,le_div_iff₀ (sub_pos.mpr l)]
  unfold read
  constructor <;> intro h <;> linarith

lemma minus_lt (l : c.1 < a.1) (s : ℝ) :
    read a s < read c s ↔ s < meet a c := by
  rw [meet,lt_div_iff₀ (sub_pos.mpr l)]
  unfold read
  constructor <;> intro h <;> linarith

structure Span (R : Finset Ray) (a : Ray) (s t : ℝ) : Prop where
  lt : s < t
  start : edge R a s
  finish : edge R a t
  valid : ∀ u, under R u (read a u) ↔ s < u ∧ u < t

def bordered (R : Finset Ray) (a : Ray) :=
  (∃ r ∈ R, a.1 < r.1) ∧ (∃ r ∈ R, r.1 < a.1)

theorem span_exists (b : bordered R a) (o : under R w (read a w)) :
    ∃ s t, Span R a s t := by
  let L := R.filter fun r => a.1 < r.1
  let H := R.filter fun r => r.1 < a.1
  obtain ⟨r,er,f⟩ := exists_max_image L (meet a) (by simpa only [L,filter_nonempty_iff] using b.1)
  obtain ⟨q,eq,g⟩ := exists_min_image H (meet a) (by simpa only [H,filter_nonempty_iff] using b.2)
  obtain ⟨i,l⟩ := mem_filter.mp er
  obtain ⟨j,h⟩ := mem_filter.mp eq
  have le := ((plus_lt l w).mp (o _ i)).trans ((minus_lt h w).mp (o _ j))
  have flat (c) (k : c ∈ R) (e : a.1 = c.1) (t : ℝ) : read a t < read c t := by
    have z := o c k
    unfold read at *
    rwa [e,add_lt_add_iff_right] at z ⊢
  have both (c) (k : c ∈ R) (t : ℝ) (el : meet a r ≤ t) (eh : t ≤ meet a q) :
      read a t ≤ read c t := by
    rcases lt_trichotomy a.1 c.1 with u|u|u
    · exact (plus u t).mpr ((f c (mem_filter.mpr ⟨k,u⟩)).trans el)
    · exact (flat c k u t).le
    exact (minus u t).mpr (eh.trans (g c (mem_filter.mpr ⟨k,u⟩)))
  refine ⟨_,_,le,⟨fun c k => both c k _ le_rfl le.le,r,i,meet_eq a r l.ne⟩,
    ⟨fun c k => both c k _ le.le le_rfl,q,j,meet_eq a q h.ne'⟩,?_⟩
  intro t
  constructor
  · exact fun d => ⟨(plus_lt l t).mp (d r i),(minus_lt h t).mp (d q j)⟩
  rintro ⟨left,right⟩ c k
  rcases lt_trichotomy a.1 c.1 with u|u|u
  · exact (plus_lt u t).mpr (lt_of_le_of_lt (f c (mem_filter.mpr ⟨k,u⟩)) left)
  · exact flat c k u t
  exact (minus_lt u t).mpr (right.trans_le (g c (mem_filter.mpr ⟨k,u⟩)))

end
end OrchardRoots.Roof

#print axioms OrchardRoots.Roof.meet_eq
#print axioms OrchardRoots.Roof.span_exists
