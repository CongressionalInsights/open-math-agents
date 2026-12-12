import RayQuadrics
import RichMaps

namespace OrchardRoots.Motion
open Finset
open scoped Classical
noncomputable section

lemma det_line {a b p : P} (ne : a ≠ b) (h : wedge (a-p) (b-p) = 0) :
    ∃ t : ℝ, p = a + t • (b-a) := by
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at h
  by_cases e : b.1-a.1 = 0
  · have d : b.2-a.2 ≠ 0 := sub_ne_zero.mpr fun q => ne (Prod.ext (sub_eq_zero.mp e).symm q.symm)
    refine ⟨(p.2-a.2)/(b.2-a.2),Prod.ext ?_ ?_⟩
    · change p.1 = a.1 + (p.2-a.2)/(b.2-a.2)*(b.1-a.1)
      field_simp
      linear_combination -h
    change p.2 = a.2 + (p.2-a.2)/(b.2-a.2)*(b.2-a.2)
    rw [div_mul_cancel₀ _ d]
    ring
  refine ⟨(p.1-a.1)/(b.1-a.1),Prod.ext ?_ ?_⟩
  · change p.1 = a.1 + (p.1-a.1)/(b.1-a.1)*(b.1-a.1)
    rw [div_mul_cancel₀ _ e]
    ring
  change p.2 = a.2 + (p.1-a.1)/(b.1-a.1)*(b.2-a.2)
  field_simp
  linear_combination h

theorem off_three {ι : Type} [Fintype ι] {A : Finset P} {k : ℕ} (cap : Capped A k)
    {x : ι → P} (m : k+3 ≤ Fintype.card ι) (inj : Function.Injective x) (mem : ∀ i, x i ∈ A)
    {a b : P} (ne : a ≠ b) :
    ∃ i j h, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧ value (edge a b) (x i) ≠ 0 ∧
      value (edge a b) (x j) ≠ 0 ∧ value (edge a b) (x h) ≠ 0 := by
  let onLine (i : ι) := value (edge a b) (x i) = 0
  have count : (univ.filter onLine).card ≤ k := by
    refine Homot.cap_image cap _ x inj.injOn (fun i _ => mem i) a (b-a) ?_
    intro i hi
    apply det_line ne
    rw [← edge_value]
    exact (mem_filter.mp hi).2
  have h := card_filter_add_card_filter_not (s := univ) onLine
  rw [card_univ] at h
  obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ :=
    two_lt_card.mp (show 2 < (univ.filter fun i => ¬ onLine i).card by omega)
  exact ⟨i,j,l,ij,il,jl,(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hl).2⟩

end
end OrchardRoots.Motion
