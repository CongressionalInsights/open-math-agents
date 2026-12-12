import PencilSigns

/-!
# A large sign change costs at least as many actual sample events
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

open Grouping (Close nearby unique)
variable {j i₀ : Line} {f : ℕ}

open scoped symmDiff
variable {b e N₀ : ℕ} {I : ℝ² → Finset (Finset ℝ²)} {τ σ : ℝ}


lemma moved (time : τ ≤ v l)
    (width : index T v y l < position T v (y l) τ + m) (sub : A ⊆ S) :
    seen h A (y l) τ ∆ seen h A (y l) (v l) ⊆
      allInputs S T h v m y l ∪ S.filter fun q =>
        (relative h 1 (y l)).value q (v l) = 0 := by
  intro q e
  have give (eq : q ∈ A) (ne : y l ≠ q)
      (s : ℝ) (a : τ ≤ s) (b : s < v l) (c : val h s (chart (y l)) = val h s (chart q)) :
      q ∈ allInputs S T h v m y l :=
    mem_filter.mpr ⟨sub eq,ne,s,c,b,width.trans_le
      (Nat.add_le_add (History.position_mono T v (y l) a) le_rfl)⟩
  rcases mem_symmDiff.mp e with ⟨ea,eb⟩|⟨ea,eb⟩
  · obtain ⟨eq,w⟩ := mem_filter.mp ea
    have le : val h (v l) (chart q) ≤ val h (v l) (chart (y l)) :=
      le_of_not_gt fun z => eb (mem_filter.mpr ⟨eq,z⟩)
    rcases le.eq_or_lt with z|z
    · exact mem_union_right _ (mem_filter.mpr ⟨sub eq,by simp [relative_value,z]⟩)
    obtain ⟨s,a,b,c⟩ := crosses_by time w.le z
    exact mem_union_left _ (give eq (by rintro rfl; exact lt_irrefl _ w) s a b c.symm)
  obtain ⟨eq,w⟩ := mem_filter.mp ea
  have le : val h τ (chart q) ≤ val h τ (chart (y l)) :=
    le_of_not_gt fun z => eb (mem_filter.mpr ⟨eq,z⟩)
  obtain ⟨s,a,b,c⟩ := crosses_by time le w
  exact mem_union_left _ (give eq (by rintro rfl; exact lt_irrefl _ w) s a b c)

lemma moved_bound (cap : NonCollinearFor 5 (S : Set ℝ²))
    (time : τ ≤ v l) (width : index T v y l < position T v (y l) τ + m)
    (sub : A ⊆ S) (light : (allInputs S T h v m y l).card ≤ M) :
    Belt.dist (seen h A (y l) τ) (seen h A (y l) (v l)) ≤ M+4 := by
  unfold Belt.dist
  rw [show (fun a b : ℝ² => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ℝ²) from Subsingleton.elim ..]
  exact (card_le_card (moved time width sub)).trans ((card_union_le ..).trans
    (Nat.add_le_add light (Zone.relative_cap cap one_ne_zero _ _ _ _)))

lemma retreat (T : Finset Line) (v : Line → ℝ) (p : ℝ²) (s : ℝ) :
    ∃ τ < s, position T v p τ = position T v p s := by
  suffices ∃ τ < s, ∀ l ∈ T, v l < s → v l < τ by
    obtain ⟨τ,i,w⟩ := this
    refine ⟨τ,i,le_antisymm (History.position_mono T v p i.le) (card_le_card ?_)⟩
    intro l e
    obtain ⟨a,b⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨a,w l (mem_filter.mp a).1 b⟩
  let U := T.filter fun j => v j < s
  by_cases ne : U.Nonempty
  · obtain ⟨l,i,w⟩ := exists_max_image U v ne
    obtain ⟨τ,a,b⟩ := exists_between (mem_filter.mp i).2
    exact ⟨τ,b,fun j e r => (w _ (mem_filter.mpr ⟨e,r⟩)).trans_lt a⟩
  exact ⟨s-1,by linarith,fun j e r => (ne ⟨j,mem_filter.mpr ⟨e,r⟩⟩).elim⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.moved_bound
#print axioms OrchardRoots.Broad.retreat
