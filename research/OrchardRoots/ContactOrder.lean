import SignedBins

/-!
# One contact controls all but a short part of the angular order
-/

namespace OrchardRoots.Vista
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Trio Ordered Marked position)
open Zone (Good budget)
open Gap (index)
open OneCurve (key serial group friends)
open Broad (collisions Conflict seen)
open Belt (dist triangle)
open OrchardRoots.Flow (visible)
open scoped symmDiff
variable {S X Y : Finset ℝ²} {T U : Finset Line} {p q a : ℝ²}
    {y x z : Line → ℝ²} {l j k : Line} {v : Line → ℝ} {u h w s t b c : ℝ}
    {d g m n C J K N : ℕ} {B A : Line → ℕ}

def flag (P : Prop) : ℝ := if P then (1:ℝ) else -1

lemma flag_ne (P : Prop) : flag P ≠ 0 := by unfold flag;split <;> norm_num

lemma flag_pos (ne : t ≠ s) : 0 < flag (s < t)*(t-s) := by
  unfold flag
  split
  · linarith
  next e => linarith [lt_of_le_of_ne (not_lt.mp e) ne]

lemma flag_nonneg (s t : ℝ) : 0 ≤ flag (s ≤ t)*(t-s) := by
  unfold flag
  split <;> linarith

lemma above_contact (qS : q ∈ S) (clear : q ∉ Glass.errors S X h p s) :
    0 < flag (q ∈ X)*(val h s (chart q)-val h s (chart p)) := by
  have u : q ∉ X ∆ seen h S p s := fun i => clear (mem_union_left _ i)
  have ne : val h s (chart q) ≠ val h s (chart p) :=
    fun e => clear (mem_union_right _ (mem_filter.mpr ⟨qS,e⟩))
  unfold flag
  split
  next e =>
    have hit : q ∈ seen h S p s :=
      Classical.byContradiction fun n => u (mem_symmDiff.mpr (.inl ⟨e,n⟩))
    rw [one_mul]
    exact sub_pos.mpr (mem_filter.mp hit).2
  next e =>
    have z : ¬val h s (chart p) < val h s (chart q) :=
      fun f => u (mem_symmDiff.mpr (.inr ⟨mem_filter.mpr ⟨qS,f⟩,e⟩))
    linarith [lt_of_le_of_ne (not_lt.mp z) ne]

lemma push (a i j r u s t z : ℝ) (good : 0 < a*z) (first : 0 < i*r)
    (nxt : 0 ≤ j*s) (e : a*i*t < 0) (f : a*j*u < 0) (y : z = t*r+s*u) : False := by
  have neg₁ : a*(t*r) < 0 := by
    have b : i ≠ 0 := left_ne_zero_of_mul first.ne'
    exact neg_of_mul_neg_right (show i^2*(a*(t*r)) < 0 from
      by rw [show i^2*(a*(t*r)) = (i*r)*(a*i*t) by ring]
         exact mul_neg_of_pos_of_neg first e) (sq_pos_of_ne_zero b).le
  have neg₂ : a*(s*u) ≤ 0 := by
    by_cases b : j = 0
    · simp [b] at f
    exact nonpos_of_mul_nonpos_right (show j^2*(a*(s*u)) ≤ 0 from
      by rw [show j^2*(a*(s*u)) = (j*s)*(a*j*u) by ring]
         exact mul_nonpos_of_nonneg_of_nonpos nxt f.le) (sq_pos_of_ne_zero b)
  rw [y,mul_add] at good
  linarith

lemma contact_order (qS : q ∈ S) (clear : q ∉ Glass.errors S X h p s)
    (vp : val h t (chart p) = val h t (chart a))
    (vq : val h u (chart q) = val h u (chart a))
    (ne : key h q ≠ key h a)
    (adv : flag (q ∈ X)*flag (key h a < key h q)*t <
      flag (q ∈ X)*flag (key h a < key h q)*u)
    (rev : flag (q ∈ X)*flag (t ≤ s)*key h q <
      flag (q ∈ X)*flag (t ≤ s)*key h p) : False := by
  apply push _ _ _ _ (key h q - key h p) _ (t-u) _ (above_contact qS clear)
    (flag_pos ne) (flag_nonneg t s)
  · rw [mul_sub]
    exact sub_neg.mpr adv
  · rw [mul_sub]
    exact sub_neg.mpr rev
  unfold key
  unfold Sweep.val at vp vq ⊢
  linear_combination -vp + vq

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.above_contact
#print axioms OrchardRoots.Vista.contact_order
