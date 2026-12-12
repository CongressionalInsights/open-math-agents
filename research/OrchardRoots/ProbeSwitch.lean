import ThomOrder
import SliceDerivatives

/-!
# Counting the groups where a line test can reverse on a fixed root code
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

variable {F : Form} {d : ℕ} {h u v t a b w s : ℝ} {g : ℝ → ℕ}

lemma cross_sign (e : sg a ≠ sg b) : (0 : ℝ) ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  by_contra! z
  unfold sg at e
  split_ifs at e <;> grind

lemma source_root {p : Polynomial ℝ} (mg : Monotone g) (eq : g a = g b)
    (ne : sg (p.eval a) ≠ sg (p.eval b)) : g a ∈ p.roots.toFinset.image g := by
  obtain ⟨r,inside,at0⟩ := intermediate_value_uIcc (a := a) (b := b)
    p.continuous.continuousOn (cross_sign ne)
  have nz : p ≠ 0 := by rintro rfl;exact ne (by simp)
  refine mem_image.mpr ⟨r,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr at0),?_⟩
  rcases Set.mem_uIcc.mp inside with e|e
  · exact le_antisymm ((mg e.2).trans_eq eq.symm) (mg e.1)
  exact le_antisymm (mg e.2) (eq.trans_le (mg e.1))

def switches (F : Form) (d : ℕ) (h u v : ℝ) (g : ℝ → ℕ) :=
  (univ : Finset (Fin (d+1))).biUnion fun i =>
    (probe h u v ((diff h)^[i.val] F)).roots.toFinset.image g

lemma switches_card (low : F.totalDegree ≤ d) (h u v : ℝ) (g : ℝ → ℕ) :
    (switches F d h u v g).card ≤ (d+1)*d := by
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => d) ?_).trans_eq ?_)
  · intro i _
    exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans ((low_probe ..).trans ((iterated_low ..).trans low))))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]

lemma switch_at (low : F.totalDegree ≤ d) (mg : Monotone g) (eq : g a = g b)
    (nz : slice h a F ≠ 0) (zero : (slice h a F).eval s = 0)
    (same : code (slice h a F) s d = code (slice h b F) w d)
    (below : s < u-v*a) (above : u-v*b ≤ w) : g a ∈ switches F d h u v g := by
  have ne := thom below above ((low_slice ..).trans low) ((low_slice ..).trans low)
    nz zero same
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine mem_biUnion.mpr ⟨i,mem_univ _,source_root mg eq ?_⟩
  simpa only [code,traceSign,iterated_slice,probe_value] using hi

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.switches_card
#print axioms OrchardRoots.OneCurve.switch_at
