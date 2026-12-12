import AllRules
import CoreBasis

/-!
# Turning affine determinant information into actual plane incidences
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

structure Faithful (B : Finset ℝ²) (g : ℝ² → ℝ²) : Prop where
  inj : Set.InjOn g (↑B)
  line_iff : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ p ∈ B,
    (g p ∈ line[ℝ,g a,g b] ↔ p ∈ line[ℝ,a,b])

def relabel (z : Coord B ℝ) (p : ℝ²) :=
  if h : p ∈ B then chart.symm (z ⟨p,h⟩ 0,z ⟨p,h⟩ 1) else p

lemma relabel_at (z : Coord B ℝ) (p : B) :
    chart (relabel z p.val) = (z p 0,z p 1) := by
  simp [relabel,p.property]

lemma faithful_inj (h : Shape (view (points B)) z) : Set.InjOn (relabel z) (↑B) := by
  intro p hp q hq eq
  let i : B := ⟨p,hp⟩
  let j : B := ⟨q,hq⟩
  have same : (z i 0,z i 1) = (z j 0,z j 1) :=
    (relabel_at z i).symm.trans ((congrArg chart eq).trans (relabel_at z j))
  exact chart.injective (Prod.ext ((h.same i j 0).mpr (congrArg Prod.fst same))
    ((h.same i j 1).mpr (congrArg Prod.snd same)))

lemma mem_iff_det {p a b : ℝ²} (ne : a ≠ b) :
    p ∈ line[ℝ,a,b] ↔ Balance.triple (chart p) (chart a) (chart b) = 0 := by
  constructor
  · intro h
    obtain ⟨t,eq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (line_chart h)
    rw [←eq,AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
    simp only [Balance.triple,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  intro h
  obtain ⟨t,e⟩ := Motion.det_line (p := chart p) (chart.injective.ne ne) h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t,chart.injective ?_⟩
  rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,add_comm,map_add,map_smul,map_sub]
  exact e.symm

lemma faithful_of_shape (h : Shape (view (points B)) z) : Faithful B (relabel z) := by
  have inj := faithful_inj h
  refine ⟨inj,?_⟩
  intro a ha b hb ne p hp
  have diff : relabel z a ≠ relabel z b := fun e => ne (inj ha hb e)
  rw [mem_iff_det diff,mem_iff_det ne]
  rw [relabel_at z (⟨p,hp⟩ : B),relabel_at z (⟨a,ha⟩ : B),relabel_at z (⟨b,hb⟩ : B)]
  exact (h.col ⟨p,hp⟩ ⟨a,ha⟩ ⟨b,hb⟩).symm

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.faithful_of_shape
