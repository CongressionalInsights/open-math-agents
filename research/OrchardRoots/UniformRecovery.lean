import JoinBlocks

/-!
# One rule at all large sizes even after losing a positive fraction of pivot inputs
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

variable {t : Fin 4 → ℝ²} {i : Fin 4}

variable {J I : Type} {R : ℝ² → Finset ℝ²}

def length (C : ℕ) := 4*(624*scale C)

def Works (C m : ℕ) (D : Tests (Fin (length C))) :=
  ∀ {S Y W : Finset ℝ²} {T : Finset Sweep.Line} {p : ℝ²},
    m ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ l ∈ T, l ∈ four S) →
    Busy S T C → Y ⊆ S → (∀ l ∈ T, touches Y l) → 4*C*W.card ≤ S.card → p ∈ S →
    ∃ A ⊆ S \ W, Recovery S Y A T D (scale C) m p

/-- The arity, the rule and its output bound are independent of n. Every
single label can be recovered after deleting any n/(4C) input labels. -/
theorem works (C : ℕ) (cp : 0 < C) :
    ∃ m : ℕ, 4*C ≤ m ∧ ∃ D : Tests (Fin (length C)), Works C m D ∧
      ∀ a (Q : Finset P), (∀ x ∈ Q, contains D a x) → Q.card ≤ (degree D)^2 := by
  have sp : 0 < scale C := by unfold scale; positivity
  obtain ⟨k,get⟩ := sample_control (scale C) sp
  let m := max k (4*C)
  have u : k ≤ m := le_max_left _ _
  have v : 4*C ≤ m := le_max_right _ _
  have mp : 0 < m := by omega
  obtain ⟨D,d⟩ := all_rules (Fin (length C)) (52*m+1)
  refine ⟨m,v,D,?_,few_points D⟩
  intro S Y W T p big cap sub busy ys hit w ps
  obtain ⟨t,joint,g⟩ := clear_joint sub cap busy cp w (v.trans big) mp big ps
  have sets (i : Fin 4) : ∃ F : Finset ℝ², F ⊆ S \ W ∧ t i ∈ F ∧
      ∃ l U, Core S T (scale C) m l F U := by
    obtain ⟨l,F,U,core,_,e⟩ := (g i).2
    exact ⟨F,core_free mp core,e,l,U,
      { core with sub := core.sub.trans (filter_subset ..) }⟩
  choose F small mem c using sets
  choose l U all using c
  have ctl (i) : ∃ b : Fin (624*scale C) → ℝ, From (Y ∩ F i) b ∧ ∃ R, Control (F i) b R := by
    obtain ⟨a,R,r,h⟩ := get u (all i) cap ys (fun e he => hit e ((all i).sub he))
    exact ⟨a,r,R,h⟩
  have size (i) := (all i).size
  have z : assembled F ⊆ S \ W := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact small i xi
  exact ⟨assembled F,z,⟨t,joint,F,rfl,fun i => ⟨(g i).1,mem i,l i,U i,all i⟩⟩,
    assembled_size size,z.trans sdiff_subset,combine sub size joint mem d ctl⟩

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.works
