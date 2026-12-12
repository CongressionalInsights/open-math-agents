import SweepFresh
import BlockRank
import Margin

/-!
# Normal vectors at two distinct incident lines
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S B : Finset ℝ²} {T U : Finset Line} {m C d : ℕ} {L : Line}

def normal (q s : ℝ²) : Vector2 :=
  ((chart q).2 - (chart s).2, (chart s).1 - (chart q).1)

def det3 (p q s : Vector2) := area (q-p) (s-p)

lemma on_carrier {p q s : ℝ²} (l : L ∈ four B) (hp : p ∈ L) (hq : q ∈ L)
    (hs : s ∈ L) (ne : q ≠ s) :
    ∃ t : ℝ, chart p = chart q + t • (chart s - chart q) := by
  have e := line_through l hq hs ne
  obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (line_chart (x := q) (y := s) (z := p) (by rwa [e]))
  exact ⟨t,by rw [←eq,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm]⟩

lemma det_zero {p q s : ℝ²} (l : L ∈ four B) (hp : p ∈ L) (hq : q ∈ L)
    (hs : s ∈ L) (ne : q ≠ s) :
    det3 (chart p) (chart q) (chart s) = 0 := by
  obtain ⟨t,eq⟩ := on_carrier l hp hq hs ne
  rw [eq]
  simp only [det3,area,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma on_det_zero {p q s : ℝ²} (l : L ∈ four B) (hq : q ∈ L)
    (hs : s ∈ L) (ne : q ≠ s) (eq : det3 (chart p) (chart q) (chart s) = 0) :
    p ∈ L := by
  obtain ⟨t,e⟩ := Motion.det_line (p := chart p) (chart.injective.ne ne) eq
  rw [←line_through l hq hs ne]
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t,chart.injective ?_⟩
  rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm,map_add,map_smul,map_sub]
  exact e.symm

theorem directions {M : Line} {p q s y z : ℝ²} (l : L ∈ four B) (k : M ∈ four B)
    (lm : L ≠ M) (hp : p ∈ L) (hp' : p ∈ M) (hq : q ∈ L) (hs : s ∈ L)
    (hy : y ∈ M) (hz : z ∈ M) (ne : q ≠ s) (ny : y ≠ z) (py : p ≠ y) :
    area (normal q s) (normal y z) ≠ 0 := by
  intro bad
  have h := det_zero l hp hq hs ne
  obtain ⟨t,e⟩ := on_carrier k hp' hy hz ny
  rw [e] at h
  have b : y ∈ L := by
    apply on_det_zero l hq hs ne
    simp only [det3,area,normal,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h bad ⊢
    linear_combination h - t * bad
  exact lm ((line_through l hp b py).symm.trans (line_through k hp' hy py))

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.directions
