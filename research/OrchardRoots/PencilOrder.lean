import PinGeometry

/-!
# One angular order for every mark of every original line
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

def Ordered (S : Finset ℝ²) (T : Finset Line) (h : ℝ) (v : Line → ℝ) :=
  ∀ L ∈ T, ∀ p ∈ S, p ∈ L → ∀ q ∈ S, q ∈ L →
    val h (v L) (chart p) = val h (v L) (chart q)

lemma any_shear (sub : ∀ l ∈ T, l ∈ four S)
    (ok : Set.InjOn (coord h) (↑(S.image chart))) : ∃ v, Ordered S T h v := by
  have one (l : Line) (a : l ∈ T) : ∃ t : ℝ, ∀ p ∈ S, p ∈ l → ∀ q ∈ S, q ∈ l →
      val h t (chart p) = val h t (chart q) := by
    obtain ⟨⟨x,hx,y,hy,ne,e⟩,_⟩ := sub _ a
    obtain ⟨t,j⟩ := on_join ok (mem_image_of_mem chart hx) (mem_image_of_mem chart hy)
      (chart.injective.ne ne)
    refine ⟨t,fun p _ hp q _ hq => ?_⟩
    rw [←e] at hp hq
    exact (j _ (line_chart hp)).trans (j _ (line_chart hq)).symm
  choose! v hv using one
  exact ⟨v,hv⟩

theorem order_exists (sub : ∀ l ∈ T, l ∈ four S) : ∃ h v, Ordered S T h v := by
  obtain ⟨h,ok⟩ := shear (S.image chart)
  exact ⟨h,any_shear sub ok⟩

lemma one_level {x y z : Pt} {t : ℝ} (e : val h t x = val h t y)
    (f : val h t x = val h t z) : Balance.det3 x y z = 0 := by
  simp only [Sweep.val,coord] at e f
  simp only [Balance.det3,Balance.area,Prod.fst_sub,Prod.snd_sub]
  by_cases zero : t = 0
  · rw [zero,zero_mul,zero_mul,add_zero,add_zero] at e f
    rw [←e,←f];ring
  apply (mul_eq_zero.mp (show t * ((y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)) = 0 by
    linear_combination (x.2-z.2)*e + (y.2-x.2)*f)).resolve_left zero

lemma partner (hL : L ∈ four S) (_hp : p ∈ L) :
    ∃ q ∈ S, q ∈ L ∧ p ≠ q := by
  obtain ⟨q,hq,y,hy,b⟩ := one_lt_card.mp
    (show 1 < (S.filter fun z => z ∈ L).card by rw [four_points hL]; decide)
  by_cases e : p = q
  · exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,e.symm ▸ b⟩
  exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,e⟩

lemma Ordered.unique (o : Ordered S T h v) (sub : ∀ l ∈ T, l ∈ four S)
    (hp : p ∈ S) (l : L ∈ T) (lp : p ∈ L) (k : M ∈ T) (kp : p ∈ M)
    (e : v L = v M) : L = M := by
  obtain ⟨q,hq,qm,ne⟩ := partner (sub _ k) kp
  obtain ⟨s,hs,sl,ps⟩ := partner (sub _ l) lp
  have a : val h (v L) (chart q) = val h (v L) (chart p) := by
    rw [e]
    exact o M k q hq qm p hp kp
  have ql := Balance.on_det_zero (p := q) (sub _ l) lp sl ps
    (one_level a (a.trans (o L l p hp lp s hs sl)))
  exact (line_through (sub _ l) lp ql ne).symm.trans (line_through (sub _ k) kp qm ne)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.order_exists
#print axioms OrchardRoots.History.Ordered.unique
