import ShapePlacement
import PivotBlocks

/-!
# One placement evades the proposed lists at every undetected mark
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Motion Balance Freeze OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y : Finset ℝ²} {T U : Finset Sweep.Line} {l : Sweep.Line}
  {q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {z : Coord B ℝ}
  {m C M r : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ}

lemma pack (R : ℝ² → Finset ℝ²) (size : ∀ p, (R p).card ≤ 6) (B : Finset ℝ²) :
    ∃ W : Avoid (↥B), ∀ i : ↥B, ∀ u ∈ R i, ∃ j, ∀ b, W i b j = atPt (chart u) b := by
  have avail (i : B) : ∃ w : Fin 6 → ℝ², ∀ u ∈ R i, ∃ j, w j = u := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(R i) ≤ Fintype.card (Fin 6) by simpa using size i)
    refine ⟨Function.extend f Subtype.val 0,fun u hu => ⟨f ⟨u,hu⟩,?_⟩⟩
    exact f.injective.extend_apply Subtype.val 0 ⟨u,hu⟩
  choose w h using avail
  refine ⟨fun i b j => atPt (chart (w i j)) b,?_⟩
  intro i u hu
  obtain ⟨j,rfl⟩ := h i u hu
  exact ⟨j,fun _ => rfl⟩

def unlisted (B : Finset ℝ²) (D : Tests (Fin r)) (a : Fin r → ℝ) (l : Sweep.Line) : Prop :=
  ∃ p ∈ B, p ∈ l ∧ ¬contains D a (chart p)

theorem escape_placement (cap : NonCollinearFor 5 (B : Set ℝ²)) (sub : ∀ l ∈ U, l ∈ four B)
    (ys : Y ⊆ B) (fix : Fixes B Y a) (hit : ∀ l ∈ U, q l ∈ Y)
    (d : AllRules D M) (bn : B.card ≤ M)
    (R : ℝ² → Finset ℝ²) (size : ∀ p, (R p).card ≤ 6) :
    ∃ g L, Track.Placement B U q g L ∧
      ∀ t ∈ B, g t ∈ R t ∨ g t = t → g t = t ∧ contains D a (chart t) := by
  obtain ⟨W,h⟩ := pack R size B
  obtain ⟨z,sh,lock,avoid⟩ := d (↥B) (by rwa [Fintype.card_coe]) (points B) a W
  have fixed (l) (hl : l ∈ U) : relabel z (q l) = q l := by
    let i : B := ⟨q l,ys (hit l hl)⟩
    have e (b) : z i b = view (points B) i b := by
      apply lock
      intro v p f
      rw [fix v p f i (hit l hl)]
      fin_cases b <;> rfl
    apply chart.injective
    rw [relabel_at z i,e 0,e 1]
    rfl
  obtain ⟨L,p⟩ := placement_of_shape (faithful_of_shape sh) cap sub fixed
  refine ⟨relabel z,L,p,?_⟩
  intro t ht m
  let i : B := ⟨t,ht⟩
  have good (b : Fin 2) : z i b = view (points B) i b ∧ listed D a (view (points B) i b) := by
    refine (avoid i b).resolve_right ?_
    rintro ⟨ne,out⟩
    have val : z i b = atPt (chart (relabel z t)) b := by
      rw [relabel_at z i]
      fin_cases b <;> rfl
    rcases m with mem|eq
    · obtain ⟨j,e⟩ := h i _ mem
      exact out j (val.trans (e b).symm)
    rw [eq] at val
    exact ne val
  refine ⟨chart.injective ?_,fun b => (good b).2⟩
  rw [relabel_at z i,(good 0).1,(good 1).1]
  rfl

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.escape_placement
