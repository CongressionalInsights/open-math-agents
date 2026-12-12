import PivotTransfer
import OneReading

/-!
# Quadratically few four-point lines have even one point with two independent motions
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}
variable {Y : Finset ℝ²} {a : Fin r → ℝ} {p : ↥B} {H : Sweep.Line}

def Wide (B : Finset ℝ²) (a : Fin r → ℝ) (L : Sweep.Line) :=
  ∃ i : B, (i:ℝ²) ∈ L ∧ Available (points B) a i

lemma held (fix : Fixes B Y a) :
    ∀ q ∈ Y, ¬∃ j : B, (j:ℝ²) = q ∧ Available (points B) a j := by
  intro q hq e
  obtain ⟨j,rfl,v⟩ := e
  obtain ⟨u,p,g,w⟩ := v (1,0)
  exact zero_ne_one (α := ℝ) (congrArg Prod.fst ((fix u p g j hq).symm.trans w))

theorem few_wide (K : ℕ) (kp : 0 < K) :
    ∃ N : ℕ, ∀ {B Y : Finset ℝ²} {U : Finset Sweep.Line} {r : ℕ} {a : Fin r → ℝ},
      N ≤ B.card → NonCollinearFor 5 (B : Set ℝ²) → (∀ l ∈ U, l ∈ four B) →
      Y ⊆ B → Fixes B Y a → (∀ l ∈ U, ∃ q ∈ Y, q ∈ l) →
      K*(U.filter (Wide B a)).card < B.card^2 := by
  obtain ⟨N,few⟩ := Fixed.few_mobile K kp
  refine ⟨N,?_⟩
  intro B Y U r a big cap sub ys fix hit
  let V := U.filter (Wide B a)
  let good (p : ℝ²) := ∃ i : B, (i:ℝ²) = p ∧ Available (points B) a i
  have all (l) (h : l ∈ V) : (∃ q ∈ Y, q ∈ l) ∧ ∃ p ∈ B, p ∈ l ∧ good p := by
    obtain ⟨hl,i,p,v⟩ := mem_filter.mp h
    exact ⟨hit l hl,i,i.property,p,i,rfl,v⟩
  obtain ⟨x,y,z,o,inY,onX⟩ := pick_trio (fun l h => sub l (mem_filter.mp h).1)
    all ys (held fix)
  apply few big cap o
  intro l hl b
  obtain ⟨i,e,av⟩ := onX l hl
  obtain ⟨u,p,fr,t⟩ := av b
  obtain ⟨f,s,h⟩ := extend_motion o inY fix p fr
  rw [←e]
  exact ⟨f,f,s,(h i).trans t⟩

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.few_wide
