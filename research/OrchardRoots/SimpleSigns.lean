import SignField

/-!
# A simple zero forces both signs over any ordered field
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Polynomial
variable {A J I : Type} {u : Ultrafilter A}
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] [TopologicalSpace E] [OrderTopology E]

lemma double_sign {x : E} {p : E[X]} (h : p.eval x = 0) (d : p.derivative.eval x ≠ 0) :
    ∃ a b : E, p.eval a < 0 ∧ 0 < p.eval b := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from h)
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at d
  have near : ∀ᶠ y in 𝓝 x, q.eval x * q.eval y > 0 :=
    (tendsto_const_nhds.mul (q.continuousAt (a := x))).eventually_const_lt
      (mul_self_pos.mpr d)
  obtain ⟨a,an,al⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Set.Iio x))).and
    (eventually_mem_nhdsWithin)).exists
  obtain ⟨b,bn,bl⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi x))).and
    (eventually_mem_nhdsWithin)).exists
  have na : a-x < 0 := sub_neg.mpr al
  have nb : 0 < b-x := sub_pos.mpr bl
  rcases mul_pos_iff.mp an with ha|ha <;> rcases mul_pos_iff.mp bn with hb|hb
  · exact ⟨a,b,by simpa using mul_neg_of_neg_of_pos na ha.2,
      by simpa using mul_pos nb hb.2⟩
  · exact (ha.1.not_gt hb.1).elim
  · exact (hb.1.not_gt ha.1).elim
  exact ⟨b,a,by simpa using mul_neg_of_pos_of_neg nb hb.2,
    by simpa using mul_pos_of_neg_of_neg na ha.2⟩

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.double_sign
