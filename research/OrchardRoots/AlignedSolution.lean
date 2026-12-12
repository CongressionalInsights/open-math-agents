import AlignedCubic

/-!
# The aligned-joins step of the sparse-pairing reduction
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section

theorem aligned_solution : OMA.R_Green69_green_69_R1_H2_R1.H2 := by
  intro k hk
  refine ⟨k+3,by omega,?_⟩
  intro δ hδ
  obtain ⟨c,hc,N,get⟩ := table_cubic k (by omega) δ hδ
  refine ⟨c,hc,N,?_⟩
  intro A T p hn cap marks S st dense j F num valid sep
  obtain ⟨e⟩ : Nonempty (Fin (k+3) ↪ ↥F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using num)
  let f := fun i => (e i).val
  have mem (i) : f i ∈ F := (e i).property
  have good (i) : parallelLists T S p j (f i) := by
    obtain ⟨hh,hh'⟩ := valid (f i) (mem i)
    exact ⟨fun u hu => ⟨(hh u hu).1,(hh u hu).2.2⟩,hh'⟩
  have diff (u) (hu : u ∈ S) : Function.Injective (fun i => f i u) :=
    fun i l h => e.injective (Subtype.ext (sep _ (mem i) _ (mem l) u hu u hu h))
  obtain ⟨x,z,y,s,o⟩ := joins_to_table (0 : Fin (k+3)) marks st f good diff
  exact get hn cap o dense

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.aligned_solution
