import Both
import High
import CaseTwo

/-!
# Two sufficient pairs of hypotheses for both original problems

The forward implication uses the verified member of Green R1 or the
two verified members of Green R5, then applies the Green-to-Erdős transfer.
-/
namespace OrchardRoots
open Finset Green69
open scoped Classical

theorem both_of_pairing
    (sparse : OMA.R_Green69_green_69_R1_H2_R1.H1)
    (joins : OMA.R_Green69_green_69_R1_H2_R1.H2) :
    (type_of% @Green69.green_69) ∧ (type_of% @Erdos101.erdos_101) := by
  have g := OMA.R_Green69_green_69_R1.main OMA.CaseTwoSolution
    (OMA.R_Green69_green_69_R1_H2_R1.main sparse joins)
  exact ⟨g,green_implies_erdos g⟩

theorem both_of_low
    (joins : OMA.R_Green69_green_69_R1_H2_R1.H2) :
    OMA.R_Green69_green_69_R5.H4 ↔
      (type_of% @Green69.green_69) ∧ (type_of% @Erdos101.erdos_101) :=
  joint (Energy.r5_high_of_joins joins)

/-- Green's statement implies the aligned-joins criterion because every
base line already supplies a distinct ordered pair with a third point. -/
theorem joins_of_green (h : type_of% @Green69.green_69) :
    OMA.R_Green69_green_69_R1_H2_R1.H2 := by
  intro k _
  refine ⟨1,by decide,?_⟩
  intro δ hδ
  obtain ⟨c,hc,applyGreen⟩ := h k δ hδ
  refine ⟨c,hc,0,?_⟩
  intro A T p _ cap marks S st many _ _ _ _ _
  apply applyGreen A cap
  apply many.trans
  apply Nat.cast_le.mpr
  change S.card ≤ (rich A).card
  apply card_le_card_of_injOn (fun ℓ => (p ℓ 0,p ℓ 1))
  · intro ℓ hl
    obtain ⟨inj,mem,eq⟩ := marks ℓ (st hl)
    have col : p ℓ 2 ∈ line[ℝ,p ℓ 0,p ℓ 1] := eq.le (mem 2).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem 0).1,(mem 1).1⟩,
      inj.ne (show (0 : Fin 3) ≠ 1 by decide),p ℓ 2,(mem 2).1,
      inj.ne (show (2 : Fin 3) ≠ 0 by decide),inj.ne (show (2 : Fin 3) ≠ 1 by decide),col⟩
  · intro ℓ hl r hr e
    obtain ⟨e₀,e₁⟩ := Prod.mk.inj e
    exact (marks ℓ (st hl)).2.2.trans
      ((show line[ℝ,p ℓ 0,p ℓ 1] = line[ℝ,p r 0,p r 1] by rw [e₀,e₁]).trans
        (marks r (st hr)).2.2.symm)

theorem exact_joins_split :
    ((type_of% @Green69.green_69) ∧ (type_of% @Erdos101.erdos_101)) ↔
      (OMA.R_Green69_green_69_R1_H2_R1.H2 ∧ OMA.R_Green69_green_69_R5.H4) :=
  ⟨fun h => ⟨joins_of_green h.1,low_of_green h.1⟩,
   fun h => (both_of_low h.1).mp h.2⟩

#print axioms both_of_pairing
#print axioms both_of_low
#print axioms joins_of_green
#print axioms exact_joins_split
end OrchardRoots
