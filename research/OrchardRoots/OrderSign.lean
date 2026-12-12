import JoinSight

/-!
# Order and distances on a full pencil, with ties
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

def bounds (s u t : ℝ) := (s ≤ u ∧ u ≤ t) ∨ (t ≤ u ∧ u ≤ s)

lemma bounds.flip (e : bounds s u t) : bounds t u s := e.symm

lemma between_height (i : bounds s u t) (p q : ℝ²) (h : ℝ) :
    bounds (val h s (chart q) - val h s (chart p))
      (val h u (chart q) - val h u (chart p)) (val h t (chart q) - val h t (chart p)) := by
  have go {s t : ℝ} (a : s ≤ u) (b : u ≤ t) :
      bounds (val h s (chart q) - val h s (chart p))
        (val h u (chart q) - val h u (chart p)) (val h t (chart q) - val h t (chart p)) := by
    unfold Sweep.val
    rcases le_total (coord h (chart p)) (coord h (chart q)) with c|c
    · left
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
    right
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
  exact i.elim (fun k => go k.1 k.2) (fun k => (go k.1 k.2).flip)

lemma sweep_dist (S : Finset ℝ²) (h : ℝ) (p : ℝ²) (i : bounds s u t) :
    dist (seen h S p s) (seen h S p u) ≤ dist (seen h S p s) (seen h S p t) := by
  apply card_le_card
  intro q e
  have g := between_height i p q h
  simp only [seen,mem_symmDiff,mem_filter] at e ⊢
  rcases e with ⟨⟨l,b⟩,c⟩|⟨⟨l,b⟩,c⟩
  · refine .inl ⟨⟨l,b⟩,fun d => c ⟨l,?_⟩⟩
    rcases g with v|v
    · exact sub_pos.mp ((sub_pos.mpr b).trans_le v.1)
    exact sub_pos.mp ((sub_pos.mpr d.2).trans_le v.1)
  refine .inr ⟨⟨l,?_⟩,c⟩
  rcases g with v|v
  · exact sub_pos.mp ((sub_pos.mpr b).trans_le v.2)
  exact (c ⟨l,sub_pos.mp ((sub_pos.mpr b).trans_le v.2)⟩).elim

def splitAt (x y : ℝ) := (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0)

lemma foot_time (u₀ : Good S h) (ep : p ∈ S) (ea : a ∈ S) (ne : p ≠ a)
    (i : splitAt ((relative h 1 a).value p s) ((relative h 1 a).value p t)) :
    bounds s (time h p a) t := by
  have f := tie u₀ ep ea ne
  simp only [relative_value,one_mul] at i
  by_contra no
  unfold bounds at no
  rcases lt_or_ge (time h p a) (min s t) with g|g
  · have b := between_height (Or.inl ⟨(lt_min_iff.mp g).1.le,show s ≤ max s t from le_max_left ..⟩
      : bounds (time h p a) s (max s t)) a p h
    have c := between_height (Or.inl ⟨(lt_min_iff.mp g).2.le,show t ≤ max s t from le_max_right ..⟩
      : bounds (time h p a) t (max s t)) a p h
    rw [f,sub_self] at b c
    unfold bounds at b c
    unfold splitAt at i
    grind
  have e : max s t < time h p a := by grind
  have b := between_height (Or.inl ⟨min_le_left ..,(max_lt_iff.mp e).1.le⟩
    : bounds (min s t) s (time h p a)) a p h
  have c := between_height (Or.inl ⟨min_le_right ..,(max_lt_iff.mp e).2.le⟩
    : bounds (min s t) t (time h p a)) a p h
  rw [f,sub_self] at b c
  unfold bounds at b c
  unfold splitAt at i
  grind

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.between_height
#print axioms OrchardRoots.Glass.sweep_dist
#print axioms OrchardRoots.Glass.foot_time
