import Mathlib

open Module Submodule

namespace PencilLinks
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two distinct pencils in a space of cubic forms of dimension at most three. -/
theorem pencil_link {A B H : Submodule K V} (ha : finrank K A = 2)
    (hb : finrank K B = 2) (hne : A ≠ B) (hA : A ≤ H) (hB : B ≤ H)
    (hH : finrank K H ≤ 3) : finrank K (A ⊓ B : Submodule K V) = 1 := by
  have hnot : ¬ A ≤ B := fun h => hne (eq_of_le_of_finrank_le h (by omega))
  have hlt := finrank_lt_finrank_of_lt (inf_lt_left.mpr hnot)
  have hsum := A.finrank_sup_add_finrank_inf_eq B
  have hsup := finrank_mono (sup_le hA hB)
  omega

/-- A mark evaluation kills two pencils and distinguishes the third. The two
lines of pairwise intersection inside that third pencil must coincide. -/
theorem separator {A B C : Submodule K V} (ev : V →ₗ[K] K)
    (hA : A ≤ LinearMap.ker ev) (hB : B ≤ LinearMap.ker ev)
    (hC : ¬ C ≤ LinearMap.ker ev) (hc : finrank K C = 2)
    (hac : 1 ≤ finrank K (C ⊓ A : Submodule K V))
    (hbc : 1 ≤ finrank K (C ⊓ B : Submodule K V)) :
    C ⊓ A = C ⊓ B ∧ finrank K (C ⊓ A : Submodule K V) = 1 := by
  let D := C ⊓ LinearMap.ker ev
  have hlt : finrank K D < finrank K C := finrank_lt_finrank_of_lt (inf_lt_left.mpr hC)
  have hAD : C ⊓ A ≤ D := inf_le_inf_left _ hA
  have hBD : C ⊓ B ≤ D := inf_le_inf_left _ hB
  have haD := finrank_mono hAD
  have hbD := finrank_mono hBD
  have heA := eq_of_le_of_finrank_le hAD (by omega)
  have heB := eq_of_le_of_finrank_le hBD (by omega)
  exact ⟨heA.trans heB.symm, by omega⟩

/-- Two skew grid pencils in a projective three-space span it. Any mark
that is a base point of both pencils must be a base point of the whole space. -/
theorem shared_base {A B H : Submodule K V} (ev : V →ₗ[K] K)
    (ha : finrank K A = 2) (hb : finrank K B = 2) (hh : finrank K H = 4)
    (hA : A ≤ H) (hB : B ≤ H) (hd : A ⊓ B = ⊥)
    (ea : A ≤ LinearMap.ker ev) (eb : B ≤ LinearMap.ker ev) :
    H ≤ LinearMap.ker ev := by
  have hsum := A.finrank_sup_add_finrank_inf_eq B
  rw [hd, finrank_bot] at hsum
  have he := eq_of_le_of_finrank_le (sup_le hA hB) (by omega)
  rw [← he]
  exact sup_le ea eb

section Coordinates
variable {W : Type*} [AddCommGroup W] [Module K W]

theorem two_force_third (S : Submodule K W) {a b c : W} (h : a+b+c=0)
    (ha : a ∈ S) (hb : b ∈ S) : c ∈ S := by
  have he : c = -(a+b) := by
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [add_comm c (a+b)] using h
  exact he ▸ S.neg_mem (S.add_mem ha hb)

/-- Four corner coordinates span an entire additive grid. -/
theorem four_seeds (S : Submodule K W) (p : Fin 3 → Fin 3 → W)
    (hr : ∀ i, p i 0+p i 1+p i 2=0) (hc : ∀ j, p 0 j+p 1 j+p 2 j=0)
    (h00 : p 0 0 ∈ S) (h01 : p 0 1 ∈ S) (h10 : p 1 0 ∈ S) (h11 : p 1 1 ∈ S) :
    ∀ i j, p i j ∈ S := by
  have h02 := two_force_third S (hr 0) h00 h01
  have h12 := two_force_third S (hr 1) h10 h11
  have h20 := two_force_third S (hc 0) h00 h10
  have h21 := two_force_third S (hc 1) h01 h11
  have h22 := two_force_third S (hc 2) h02 h12
  intro i j
  fin_cases i <;> fin_cases j <;> assumption
end Coordinates

#print axioms pencil_link
#print axioms separator
#print axioms shared_base
#print axioms four_seeds
end PencilLinks
