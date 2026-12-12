import Placements

/-!
# Pooling the seven point sets with a line cap of twenty-eight
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}

def pool (S : Finset ℝ²) (f : Fin 7 → ℝ² → ℝ²) :=
  univ.biUnion fun i => (S.image (f i)).image chart

def entry (f : Fin 7 → ℝ² → ℝ²) (x : Sweep.Line → ℝ²) (l : Sweep.Line) (i : Fin 7) :=
  chart (f i (x l))

lemma enter {p : ℝ²} (f : Fin 7 → ℝ² → ℝ²) (h : p ∈ S) (i : Fin 7) :
    chart (f i p) ∈ pool S f :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_image_of_mem _ h)⟩

lemma pivot_in (o : Copies S T q f w) (hl : l ∈ T) : chart (q l) ∈ pool S f := by
  have h := enter f (o.pivot l hl).1 0
  rwa [(o.place _).fix l hl] at h

lemma pool_size (S : Finset ℝ²) (f : Fin 7 → ℝ² → ℝ²) :
    (pool S f).card ≤ 7*S.card := by
  apply (card_biUnion_le ..).trans
  exact (sum_le_sum (g := fun _ => S.card)
    (fun _ _ => card_image_le.trans card_image_le)).trans_eq (by simp)

lemma pool_cap (o : Copies S T q f w) : Capped (pool S f) 28 := by
  intro U us p v col
  let B (i) := (S.image (f i)).image chart
  have sub : U ⊆ univ.biUnion fun i => U ∩ B i := by
    intro x hx
    obtain ⟨i,m,h⟩ := mem_biUnion.mp (us hx)
    exact mem_biUnion.mpr ⟨i,m,mem_inter.mpr ⟨hx,h⟩⟩
  have le (i) (_hi : i ∈ (univ : Finset (Fin 7))) : (U ∩ B i).card ≤ 4 :=
    capped_of_green (cap_chart (o.place i).cap Subset.rfl) _ inter_subset_right p v
      (fun x h => col x (mem_inter.mp h).1)
  exact (card_le_card sub).trans ((card_biUnion_le ..).trans
    ((sum_le_sum le).trans_eq (by simp)))

lemma entry_same (o : Copies S T q f w)
    (m : History.Marked S T x) (hl : l ∈ T) (hr : r ∈ T) (i : Fin 7)
    (e : entry f x l i = entry f x r i) : x l = x r :=
  (o.place i).inj (m l hl).1 (m r hr).1 (chart.injective e)

lemma entry_fan (o : Copies S T q f w) (tr : Trio S T q x z) (hl : l ∈ T)
    {i j : Fin 7} (e : i ≠ j) :
    wedge (entry f x l i - chart (q l)) (entry f x l j - chart (q l)) ≠ 0 := by
  have qm (a) : q l ∈ w a l := (o.place a).fix _ hl ▸
    (o.place a).map _ hl _ (o.pivot _ hl).1 (o.pivot _ hl).2
  have xm (a) := (o.place a).map _ hl _ (tr.first _ hl).1 (tr.first _ hl).2
  have ne (a) : f a (x l) ≠ q l := by
    rw [←(o.place a).fix l hl]
    exact (o.place a).inj.ne (tr.first _ hl).1 (tr.pivot _ hl).1 (tr.xy _ hl)
  intro zero
  have onL : f j (x l) ∈ w i l := by
    refine Balance.on_det_zero ((o.place i).rich _ hl) (qm i) (xm i) (ne i).symm ?_
    simp only [Balance.det3,Balance.area,entry,wedge,Prod.fst_sub,Prod.snd_sub] at *
    linear_combination zero
  exact (o.sep _ hl).ne e
    ((line_through ((o.place i).rich _ hl) onL (qm i) (ne j)).symm.trans
      (line_through ((o.place j).rich _ hl) (xm j) (qm j) (ne j)))

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.pool_cap
#print axioms OrchardRoots.Track.entry_fan
