import RobustPencil
import EscapeCost

/-!
# A shallow window for all possible marks on earlier lines
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}

open History (Partition Ordered Trio Marked zone position position_inj)
open Window (inZone sample size_sample zoneRate)
open Gap (Earlier index)
variable {X G : Finset ℝ²} {A₀ V₀ : Finset Line}
   {x y z : Line → ℝ²} {h : ℝ} {v : Line → ℝ} {g K : ℕ}
   {P : Partition S T v m y} {c : Box}

open Zone (Good relative relative_value allInputs Prior budget Wires)
variable {d M : ℕ} {F : Tests (Fin r)} {a : ℝ²} {ρ s : ℝ} {E : ℝ² → Finset ℝ²}


def half (S Y : Finset ℝ²) (T : Finset Line) (h ρ : ℝ) (v : Line → ℝ) (m : ℕ)
    (y : Line → ℝ²) (l : Line) :=
  (allInputs S T h v m y l ∩ Y).filter fun q =>
    0 < ρ * (val h (v l) (chart q) - val h (v l) (chart (y l)))

lemma halves (u : Good S h) (tr : Trio S T y x z) (el : l ∈ T) :
    allInputs S T h v m y l ∩ Y ⊆
      half S Y T h 1 v m y l ∪ half S Y T h (-1) v m y l := by
  intro q e
  obtain ⟨a,ne,t,eq,lt,_⟩ := mem_filter.mp (mem_inter.mp e).1
  have vq : val h (v l) (chart (y l)) ≠ val h (v l) (chart q) :=
    fun d => lt.ne (Zone.unique_time u (tr.pivot _ el).1 a ne eq d)
  rcases lt_or_gt_of_ne vq with w|w
  · exact mem_union_left _ (mem_filter.mpr ⟨e,by linarith⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨e,by linarith⟩)

lemma half_window (tr : Trio S T y x z) (o : Ordered S T h v) (el : l ∈ T)
    (e : Y ⊆ S) (u : ρ ≠ 0) (aa : a ∈ S) (al : a ∈ l) (mp : 0 < m) :
    let J := relative h ρ a
    ∃ t : ℝ, half S Y T h ρ v m y l ⊆ J.below (J.act Y (v l)) t (J.value (y l) t) ∧
      J.below (J.act Y (v l)) t (J.value (y l) t) ⊆ allInputs S T h v m y l := by
  let J := relative h ρ a
  let X := half S Y T h ρ v m y l
  have endpt : J.value (y l) (v l) = 0 := by
    rw [relative_value,o l el _ (tr.pivot _ el).1 (tr.pivot _ el).2 _ aa al,sub_self,mul_zero]
  have right (t : ℝ) (time : t ≤ v l)
      (small : position T v (y l) (v l) < position T v (y l) t + m) :
      J.below (J.act Y (v l)) t (J.value (y l) t) ⊆ allInputs S T h v m y l := by
    intro p ep
    obtain ⟨b,c⟩ := mem_filter.mp ep
    obtain ⟨d,f⟩ := mem_filter.mp b
    have pos : J.value (y l) (v l) < J.value p (v l) := endpt.trans_lt f
    obtain ⟨s,ts,le,eq⟩ := Zone.transition c pos time
    refine mem_filter.mpr ⟨e d,?_,s,?_,le,
      small.trans_le (Nat.add_le_add (History.position_mono T v (y l) ts) le_rfl)⟩
    · exact fun g => (ne_of_lt pos) (congrArg (fun x => J.value x (v l)) g)
    rw [relative_value,relative_value] at eq
    exact sub_left_inj.mp (mul_left_cancel₀ u eq)
  rcases X.eq_empty_or_nonempty with w|w
  · exact ⟨v l,show X ⊆ _ from w.subset.trans (empty_subset _),
      right _ le_rfl (Nat.lt_add_of_pos_right mp)⟩
  have meet (p : ℝ²) (j : p ∈ X) : ∃ t, J.value (y l) t = J.value p t ∧
      t < v l ∧ position T v (y l) (v l) < position T v (y l) t + m := by
    obtain ⟨_,_,t,b,c⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp j).1).1
    exact ⟨t,by rw [relative_value,relative_value,b],c⟩
  choose! t eq lt close using meet
  obtain ⟨p,ep,best⟩ := exists_min_image X t w
  refine ⟨t p,?_,right _ (lt p ep).le (close p ep)⟩
  intro q j
  obtain ⟨i,b⟩ := mem_filter.mp j
  have pos : 0 < J.value q (v l) := by
    rw [relative_value,←o l el _ (tr.pivot _ el).1 (tr.pivot _ el).2 _ aa al]
    exact b
  have speed : J.speed (y l) ≤ J.speed q := le_of_not_gt fun d =>
    (endpt.trans_lt pos).not_ge (Wires.after d.le (eq q j) (lt q j).le)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp i).2,pos⟩,
    Wires.before speed (eq q j) (best q j)⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.halves
#print axioms OrchardRoots.Broad.half_window
