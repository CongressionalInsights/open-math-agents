import SevenSlots
import MirrorJoins

/-!
# Applying the three-position calculation at selected original slots
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial OrchardRoots.Cross
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}

def axisOf (x : ι → P) (i j l : ι) : Axis :=
  let v := x j - x i
  ⟨x i,v,if h : ∃ t : ℝ, x l = x i + t • v then h.choose else 0⟩

def triple (i j l : ι) : Fin 3 → ι := ![i,j,l]

lemma triple_inj (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    Function.Injective (triple i j l) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [triple,Ne.symm ij,Ne.symm il,Ne.symm jl]

lemma axis_row {f : ι → P} (inj : Function.Injective f)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (on : Straight f i j l) :
    (axisOf f i j l).row = f ∘ triple i j l ∧ (axisOf f i j l).good := by
  have a := det_line (inj.ne ij) on
  have e : f l = f i + (axisOf f i j l).time • (f j - f i) := by
    simp only [axisOf,dif_pos a]
    exact a.choose_spec
  constructor
  · ext1 c
    fin_cases c
    · rfl
    · change f i + (f j - f i) = f j
      abel
    · exact e.symm
  refine ⟨sub_ne_zero.mpr (inj.ne ij.symm),?_,?_⟩
  · intro w
    rw [w,zero_smul,add_zero] at e
    exact inj.ne il e.symm
  intro w
  rw [w,one_smul] at e
  exact inj.ne jl (by rw [e];abel)

lemma axis_cell {f h : ι → P} {p : P} {r : ι → ℝ} (c : Cell f h p r)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (a : Straight f i j l) (b : Straight h i j l) :
    Cell (axisOf f i j l).row (axisOf h i j l).row p (r ∘ triple i j l) := by
  rw [(axis_row c.distinct ij il jl a).1,(axis_row c.distinctZ ij il jl b).1]
  exact ⟨fun u => c.on _,fun u => c.nz _,fun u => c.nt _,
    fun u v ne => c.sep _ _ ((triple_inj ij il jl).ne ne)⟩

theorem axis_records (o : Table A S x z y s)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (a : ∀ u ∈ S, Straight (x u) i j l ∧ Straight (z u) i j l) :
    Records A S (fun u => axisOf (x u) i j l) (fun u => axisOf (z u) i j l) y := by
  have h (u) (hu : u ∈ S) := o.cell u hu
  refine ⟨fun u hu => o.mx _ hu _,fun u hu => o.mz _ hu _,o.my,
    fun u hu => (axis_row (h u hu).distinct ij il jl (a u hu).1).2,
    fun u hu => (axis_row (h u hu).distinctZ ij il jl (a u hu).2).2,?_,?_,?_,
    fun u hu => ⟨_,axis_cell (h u hu) ij il jl (a u hu).1 (a u hu).2⟩⟩
  · intro u hu v hv eq
    exact congrArg (fun v => axisOf v i j l) (o.sameX _ hu _ hv i eq)
  · intro u hu v hv eq
    exact congrArg (fun v => axisOf v i j l) (o.sameZ _ hu _ hv i eq)
  intro u hu v hv p q
  exact o.pair _ hu _ hv (o.sameX _ hu _ hv i (congrArg Axis.base p))
    (o.sameZ _ hu _ hv i (congrArg Axis.base q))

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.axis_records
