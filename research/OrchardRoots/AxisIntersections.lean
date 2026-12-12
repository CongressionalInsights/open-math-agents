import BinaryCubic

/-!
# All proper crossings of the retained axes lie on a single low-degree curve
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}

def CommonZeros (F : Curve) (x : I → Axis) (s : Finset I) :=
  ∀ j ∈ s, value F (x j).base = 0

def Crossings (F : Curve) (z : I → Axis) (s : Finset I) :=
  ∀ j ∈ s, ∀ i ∈ s, wedge (z j).dir (z i).dir ≠ 0 →
    ∀ p, (z j).through p → (z i).through p → p ≠ (z j).base → p ≠ (z i).base →
      value F p = 0

theorem crossings (frame : Frame s x z H) (size : H.card ≤ n)
    (ok : ∀ i ∈ s, (x i).good) (good : ∀ i ∈ s, (z i).good) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ complexity n ∧
      (CommonZeros F x s ∨ Crossings F z s) := by
  obtain ⟨h,k⟩ := direction x s ok
  have live (i) (hi : i ∈ s) :
      ∃ t, free.query (x i).base t = x i ∧ full h t ≠ 0 := by
    exact ⟨((x i).dir,(x i).time),free_pos ..,mul_ne_zero (ok i hi).2.1 (pow_ne_zero _ (k i hi))⟩
  obtain ⟨F,nz,d,a⟩ := free.alternative (full h) size frame live
  refine ⟨F,nz,d,a.imp_right ?_⟩
  intro l j hj i hi e p onj oni nj ni
  exact l p (generate_cubic e h (free_on (good j hj) (frame.span j hj) onj nj)
    (free_on (good i hi) (frame.span i hi) oni ni))

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.crossings
