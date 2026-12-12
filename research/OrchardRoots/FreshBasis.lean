import LineAvoidance
import CloseCoefficients

/-!
# An independent tuple over the entire ground field arbitrarily close to the old tuple
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open MvPolynomial
variable {A J I : Type} {u : Ultrafilter A}
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] [TopologicalSpace E] [OrderTopology E]

def Fresh (b : J → Ultra u E) : Prop :=
  let : Algebra E (Ultra u E) := (constMap u E).toAlgebra
  AlgebraicIndependent E b

omit [LinearOrder E] [IsStrictOrderedRing E] [TopologicalSpace E] [OrderTopology E] in
lemma fresh_of_avoids (v : A → J → E)
    (h : ∀ F : MvPolynomial J E, F ≠ 0 → ∀ᶠ a in (u : Filter A), eval (v a) F ≠ 0) :
    Fresh (u := u) (fun j => Germ.ofFun fun a => v a j) := by
  let : Algebra E (Ultra u E) := (constMap u E).toAlgebra
  let b : J → Ultra u E := fun j => Germ.ofFun fun a => v a j
  have e (F : MvPolynomial J E) :
      aeval b F = (Germ.ofFun (fun a => eval (v a) F) : Ultra u E) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp only [aeval_C,eval_C];rfl
    | add p q hp hq => simp only [map_add,hp,hq];rfl
    | mul_X p i hp => simp only [map_mul,hp,aeval_X,eval_X];rfl
  refine algebraicIndependent_iff.mpr ?_
  intro F zero
  by_contra ne
  have eq : ∀ᶠ a in (u : Filter A), eval (v a) F = 0 :=
    Germ.coe_eq.mp ((e F).symm.trans zero)
  obtain ⟨a,no,z⟩ := ((h F ne).and eq).exists
  exact no z

lemma curry_nonempty {f : Filter I} {g : Filter A} [f.NeBot] [g.NeBot] :
    (f.curry g).NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in f.curry g, False := by simp [h]
  exact (eventually_curry_iff.mp e).exists.choose_spec.exists.choose_spec

theorem fresh_basis (b : J → E) :
    ∃ (A : Type) (u : Ultrafilter A) (z : J → Ultra u E),
      Fresh z ∧ ∀ j, Near (z j) (b j) := by
  let S := Finset (MvPolynomial J E)
  let q := (atTop : Filter S).curry (𝓝[≠] (0:E))
  have : q.NeBot := curry_nonempty
  let w := Ultrafilter.of q
  choose c h using (fun s : S => move_away s)
  let v (a : S × E) := fun j => b j + a.2*(c a.1 j-b j)
  refine ⟨S × E,w,fun j => Germ.ofFun (fun a => v a j),fresh_of_avoids v ?_,?_⟩
  · intro F nf
    apply Eventually.filter_mono (Ultrafilter.of_le q)
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_ge_atTop ({F} : S)] with s hs
    exact move_eventually b (c s) F (h s F (hs (mem_singleton_self _)) nf)
  intro j
  apply Germ.coe_tendsto.mpr
  intro U hu
  refine Ultrafilter.of_le q (mem_curry_iff.mpr (Eventually.of_forall fun s => ?_))
  have t : Tendsto (fun x : E => b j + x*(c s j-b j)) (𝓝[≠] (0:E)) (𝓝 (b j)) := by
    have h0 : ContinuousAt (fun x : E => b j + x*(c s j-b j)) 0 := by fun_prop
    simpa only [ContinuousWithinAt,zero_mul,add_zero] using h0.continuousWithinAt (s := ({0} : Set E)ᶜ)
  exact t hu

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.fresh_basis
