import PivotScalars
import PinDegrees
import MobileFour

/-!
# A bounded number of pivot coordinates control an entire dense sample
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance Module
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}

lemma ambient_rank (core : Core S T C m L B U) (cm : 2*C ≤ m) (pos : 0 < m) :
    ∃ W : Submodule ℝ (B → P), finrank ℝ W ≤ 624*C ∧
      ∀ u, preserves (points B) u → u ∈ W := by
  have h : ∀ l ∈ U, l ∈ four B := fun l hl => (core.all l hl).1
  obtain ⟨G⟩ := exists_pairs h
  refine ⟨flex G.coeff,?_,fun _ p => G.subspace h p⟩
  let d := m ⌈/⌉ C
  have cp : 0 < C := by
    by_contra! e
    have a := core.dense
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at a
    exact (Nat.pow_pos pos).not_ge a
  have aux : m ≤ C*d := (ceilDiv_le_iff_le_mul cp).mp le_rfl
  have hd : 2 ≤ d := Nat.le_of_mul_le_mul_left (by rw [mul_comm C 2]; exact cm.trans aux) cp
  have deg (p) (hp : p ∈ B) : d ≤ (U.filter fun l => p ∈ l).card :=
    (ceilDiv_le_iff_le_mul cp).mpr (core.busy p hp)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  refine (G.pin_dimension h hd deg).trans
    ((Nat.mul_le_mul_left _ (core.size.trans (Nat.mul_le_mul_left _ aux))).trans ?_)
  exact le_of_eq (by ring)

def From (Y : Finset ℝ²) (a : Fin r → ℝ) :=
  ∀ j, ∃ p ∈ Y, ∃ b, a j = atPt (chart p) b

def Fixes (B Y : Finset ℝ²) (a : Fin r → ℝ) :=
  ∀ u, preserves (points B) u → Frozen (points B) a u →
    ∀ p : B, (p:ℝ²) ∈ Y → u p = 0

theorem core_basis (core : Core S T C m L B U) (cm : 2*C ≤ m) (pos : 0 < m)
    {Y : Finset ℝ²} (sub : Y ⊆ B) (ne : Y.Nonempty) :
    ∃ a : Fin (624*C) → ℝ, From Y a ∧ Fixes B Y a := by
  let E : Finset (↥B) := univ.filter fun p : ↥B => p.val ∈ Y
  obtain ⟨p,hp⟩ := ne
  let q : ↥B := ⟨p,sub hp⟩
  have en : E.Nonempty := ⟨q,mem_filter.mpr ⟨mem_univ q,hp⟩⟩
  obtain ⟨W,rk,all⟩ := ambient_rank core cm pos
  obtain ⟨a,get,fix⟩ := small_basis (points B) E en W rk
  refine ⟨a,?_,fun u h f q m => fix u (all _ h) f q (mem_filter.mpr ⟨mem_univ _,m⟩)⟩
  intro j
  obtain ⟨q,hq,b,t⟩ := get j
  exact ⟨q,(mem_filter.mp hq).2,b,t⟩

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.core_basis
