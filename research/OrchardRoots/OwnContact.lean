import ContactOrder
import FewOrdered

/-!
# Ordering from an independently chosen sign set at each pivot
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

abbrev Dir := Bool × Bool × Bool

def turn (u : Bool) := if u then (1:ℝ) else -1

lemma turn_ne (u : Bool) : turn u ≠ 0 := by cases u <;> norm_num [turn]

def tag (X : ℝ² → Finset ℝ²) (h : ℝ) (v s : Line → ℝ) (y x : Line → ℝ²) (j : Line) : Dir :=
  (decide (x j ∈ X (y j)), decide (key h (y j) < key h (x j)), decide (v j ≤ s j))

lemma read_flag {e : Bool} {P : Prop} [Decidable P] (q : decide P = e) :
    flag P = turn e := by
  subst e
  unfold turn flag
  by_cases a : P <;> simp [a]

lemma own_price (tr : Trio S T y x z) (u : Good S h) (o : Ordered S T h v)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) {X W : ℝ² → Finset ℝ²} {s : Line → ℝ}
    (sub : ∀ a ∈ S, W a ⊆ S) (inside : ∀ l ∈ T, x l ∈ W (y l))
    (near : ∀ l ∈ T, dist (X (y l)) (seen h (W (y l)) (x l) (s l)) ≤ d)
    {i : Dir} (fixed : ∀ j ∈ T, tag X h v s y x j = i) (e : l ∈ T) :
    (T.filter (Exceptions h (turn i.1*turn i.2.1) (turn i.1*turn i.2.2) v y x l)).card ≤ d+4 := by
  refine le_trans ?_ (Glass.errors_size
    (cap.subset (coe_subset.mpr (sub _ (tr.pivot _ e).1))) (near _ e))
  apply card_le_card_of_injOn x
  · intro j ej
    obtain ⟨a,eq,t,r⟩ := mem_filter.mp ej
    obtain ⟨f,g⟩ := Prod.mk.inj (fixed _ a)
    obtain ⟨z',_⟩ := Prod.mk.inj g
    have w := (Prod.mk.inj (Prod.mk.inj (fixed _ e)).2).2
    have p := read_flag f
    rw [eq] at p
    have q := read_flag z'
    rw [eq] at q
    rw [← p,← q] at t
    rw [← p,← read_flag w] at r
    have vp := o l e _ (tr.first _ e).1 (tr.first _ e).2 _ (tr.pivot _ e).1 (tr.pivot _ e).2
    have vq := o j a _ (tr.first _ a).1 (tr.first _ a).2 _ (tr.pivot _ a).1 (tr.pivot _ a).2
    have ne : key h (x j) ≠ key h (y j) :=
      fun bad => tr.xy _ a (u.injective (tr.first _ a).1 (tr.pivot _ a).1 bad)
    rw [eq] at vq ne
    have m := inside _ a
    rw [eq] at m
    exact Classical.byContradiction fun h => contact_order m h vp vq ne t r
  intro j ej k ek same
  obtain ⟨a,eq,_⟩ := mem_filter.mp ej
  obtain ⟨b,eq',_⟩ := mem_filter.mp ek
  have first := line_through (tr.sub _ a) (tr.first _ a).2 (tr.pivot _ a).2 (tr.xy _ a)
  have last := line_through (tr.sub _ b) (tr.first _ b).2 (tr.pivot _ b).2 (tr.xy _ b)
  rw [same,eq,← eq'] at first
  exact first.symm.trans last

lemma take_tag (T : Finset Line) (f : Line → Dir) :
    ∃ U ⊆ T, ∃ i : Dir, (∀ l ∈ U, f l = i) ∧ T.card ≤ 8*U.card := by
  let G := fun i => T.filter fun l => f l = i
  have maps : Set.MapsTo f (↑T) (↑(univ : Finset Dir)) := fun _ _ => mem_univ _
  obtain ⟨i,_,best⟩ := exists_max_image univ (fun i => (G i).card) univ_nonempty
  refine ⟨G i,filter_subset ..,i,fun l e => (mem_filter.mp e).2,?_⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine (sum_le_sum best).trans_eq ?_
  rw [sum_const,smul_eq_mul,card_univ,show Fintype.card Dir = 8 from by decide]

end
end OrchardRoots.Vista

#print axioms OrchardRoots.Vista.own_price
#print axioms OrchardRoots.Vista.take_tag
