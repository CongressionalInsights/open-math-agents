import CrossingPencils
import TwoFrames
import TwoRatios

/-!
# In a common pencil each endpoint has a single weight
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {g : Pencil} {r : Fin 3 → ℝ}

def Axis.next (a : Axis) := a.base + a.dir

def speed (g : Pencil) (a : Axis) : ℝ :=
  if h : ∃ t : ℝ, g.atPt a.base = t • a.dir then h.choose else 0

lemma speed_eq (ok : a.good) (h : g.carries a) :
    g.atPt a.base = speed g a • a.dir := by
  have yes : ∃ t : ℝ, g.atPt a.base = t • a.dir := by
    by_cases e : g.atPt a.base = 0
    · exact ⟨0,by rw [e,zero_smul]⟩
    have u : wedge a.dir (g.atPt a.base) = 0 := by rw [wedge_swap,h,neg_zero]
    obtain ⟨t,_,m⟩ := one_vector ok.1 e u
    exact ⟨t,m⟩
  rw [speed,dif_pos yes]
  exact yes.choose_spec

def wt (g : Pencil) (a : Axis) := speed g a - g.scale

lemma weighted (ok : a.good) (h : g.carries a) (q : P) :
    speed g a • (a.next-q) = wt g a • (a.base-q) + g.atPt q := by
  have e := speed_eq ok h
  unfold Axis.next wt Pencil.atPt
  unfold Pencil.atPt at e
  linear_combination (norm := module) -e

lemma balance (o : Cell a.row b.row p r) (ok : a.good) (good : b.good)
    (xa : g.carries a) (zb : g.carries b) :
    wt g a • (a.base-p) = wt g b • (b.base-p) ∧
    speed g a • (a.next-p) = speed g b • (b.next-p) := by
  have sep : wedge (a.base-p) (a.next-p) ≠ 0 := o.sep 0 1 (by decide)
  have f : wedge (a.base-p) (b.base-p) = 0 := o.on.col 0
  have h : wedge (a.next-p) (b.next-p) = 0 := o.on.col 1
  have e : wt g a • (a.base-p) - wt g b • (b.base-p) =
      speed g a • (a.next-p) - speed g b • (b.next-p) := by
    rw [weighted ok xa,weighted good zb,add_sub_add_right_eq_sub]
  have v (x z : P) (s t : ℝ) (w : wedge x z = 0) :
      wedge (s • x - t • z) x = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at w ⊢
    linear_combination t*w
  have zero := Fixed.independent sep (v _ _ (wt g a) (wt g b) f)
    (by rw [e]; exact v _ _ _ _ h)
  exact ⟨sub_eq_zero.mp zero,sub_eq_zero.mp (e.symm.trans zero)⟩

theorem pencil_weights (o : Cell a.row b.row p r) (ok : a.good) (good : b.good)
    (xa : g.carries a) (zb : g.holds b) :
    wt g a ≠ 0 ∧ wt g b ≠ 0 ∧ wt g a • (a.base-p) = wt g b • (b.base-p) := by
  obtain ⟨e,m⟩ := balance o ok good xa zb.1
  have nz : speed g b ≠ 0 := fun z => zb.2 (by rw [speed_eq good zb.1,z,zero_smul])
  have apart : a.base ≠ p := o.apart (show (0:Fin 3) ≠ 1 by decide)
  have diff : a.next ≠ b.next := o.separated (show (1:Fin 3) ≠ 0 by decide)
  have bp : b.base ≠ p := by
    have b0 := (o.on 0).2
    intro bp
    have d : b.row 0 - p = 0 := sub_eq_zero.mpr bp
    rw [b0] at d
    exact o.separated (show (0:Fin 3) ≠ 1 by decide)
      (sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left (neg_ne_zero.mpr (o.nz 0))))
  have wx : wt g a ≠ 0 := by
    intro t
    rw [t,zero_smul] at e
    have u := (smul_eq_zero.mp e.symm).resolve_right (sub_ne_zero.mpr bp)
    have w : speed g a = speed g b := (sub_eq_zero.mp t).trans (sub_eq_zero.mp u).symm
    rw [w] at m
    have w1 := congrArg (fun z : P => (speed g b)⁻¹ • z) m
    simp only [inv_smul_smul₀ nz] at w1
    apply diff
    linear_combination (norm := module) w1
  refine ⟨wx,fun u => ?_,e⟩
  rw [u,zero_smul] at e
  exact (sub_ne_zero.mpr apart) ((smul_eq_zero.mp e).resolve_left wx)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.pencil_weights
