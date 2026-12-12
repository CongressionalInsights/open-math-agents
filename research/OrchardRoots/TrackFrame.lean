import TrackQuadratic

/-!
# Selecting actual neighbors that span all retained tests, including at hypothetical rows
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}

def scores (b : Axis) := tests b.row

def pos (a : Axis) : Probe (Fin 3) := (moving a.row 0,0,1,2)

lemma score_meet (a b : Axis) : (scores b (pos a)).fst = meet a b := by
  rw [←trio_meet]
  rfl

def Scan.inc (d : Scan B) (H : Finset Axis) (p : P) :=
  belongs (H ×ˢ (univ : Finset (Fin 2))) (fun i => readFn (d.fn i) p)

lemma in_test (d : Scan B) (p : P) (i : Fin 2) (h : scores b ∈ generated scores H) :
    d.inc H p (fun t => d.weight i t * meet (d.query p t) b) := by
  simp only [←score_meet]
  generalize scores b = f at h ⊢
  unfold generated at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    have e := belongs.mem (i := (v,i)) (s := H ×ˢ univ) (f := fun j => readFn (d.fn j) p)
      (mem_product.mpr ⟨hv,mem_univ i⟩)
    rw [show (fun t => d.weight i t * (scores v (pos (d.query p t))).fst) =
      readFn (d.fn (v,i)) p by ext t; rw [d.read,score_meet]]
    exact e
  | zero =>
    simp only [Pi.zero_apply,TrivSqZeroExt.fst_zero,mul_zero]
    exact Submodule.zero_mem _
  | add q r _ _ u v =>
    have e := belongs.add u v
    simp only [Pi.add_apply,TrivSqZeroExt.fst_add,mul_add]
    exact e
  | smul r q _ u =>
    have e := belongs.smul u r
    simp only [Pi.smul_apply,TrivSqZeroExt.fst_smul,smul_eq_mul]
    exact (show (fun t => d.weight i t * (r * (q (pos (d.query p t))).fst)) =
      r • (fun t => d.weight i t * (q (pos (d.query p t))).fst) by
        ext;simp;ring).symm ▸ e

structure Frame (s : Finset I) (x z : I → Axis) (H : Finset Axis) : Prop where
  zero : ∀ j ∈ s, ∀ b ∈ H, meet (x j) b = 0
  span : ∀ j ∈ s, scores (z j) ∈ generated scores H

theorem frame_bound :
    ∃ M : ℕ, ∀ {I : Type} {s : Finset I} {x z : I → Axis} {n K : ℕ},
      0 < n → n^2 ≤ K*s.card → (s.image x).card ≤ n → (s.image z).card ≤ n →
      (∀ j ∈ s, ∀ l ∈ s, x j = x l → z j = z l → j = l) →
      (∀ j ∈ s, meet (x j) (z j) = 0) →
      ∃ H : Finset Axis, H.card ≤ M ∧
        ∃ T ⊆ s, n^2 ≤ budget M K * T.card ∧ Frame T x z H := by
  obtain ⟨W,fg,hw⟩ := limited_tests (Fin 3)
  have := Module.Finite.of_fg fg
  refine ⟨Module.finrank ℝ W,?_⟩
  intro I s x z n K hn mass xn zn uniq zero
  obtain ⟨H,b,T,u,t,m⟩ := select_generators hn x z scores W (fun v => hw v.row)
    (fun a b => meet a b = 0) mass xn zn uniq zero
  exact ⟨H,b,T,u,t,fun i hi => (m i hi).2,fun i hi => (m i hi).1⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.in_test
#print axioms OrchardRoots.Track.frame_bound
