import ScalarLock
import ActualShift

/-!
# Algebraic, locked and listed coordinates in the parameter limit
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Motion Balance Freeze

variable {A J I : Type} {w : Ultrafilter A}

abbrev Ground (w : Ultrafilter A) (y : A → J → ℝ) :=
  IntermediateField.adjoin ℚ (Set.range (up w y))

def view (x : I → P) : Coord I ℝ := fun i => atPt (x i)

lemma free_unlocked [Finite I] [Finite J] (x : A → I → P) (y : A → J → ℝ)
    (i : I) (b : Fin 2)
    (tr : Transcendental (Ground w y) (lift w (fun a => view (x a)) i b)) :
    ∀ᶠ a in (w : Filter A), ¬Locked (x a) (y a) i b := by
  let c := fun _ : Unit => lift w (fun a => view (x a)) i b
  have ind : AlgebraicIndependent (Ground w y) c := algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨f,hf,hc,e⟩ := free_motion ind (fun _ => 1)
  obtain ⟨u,hu⟩ := represent w (velocity f ∘ liftPts w x)
  have fixed (j) : (f (up w y j)).snd = 0 :=
    hc ⟨up w y j,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self j)⟩
  have ev : ∀ᶠ a in (w : Filter A), atPt (u a i) b = 1 :=
    Germ.coe_eq.mp ((lift_velocity x u f hu i b).trans (e ()))
  filter_upwards [pass_motion x u f hf hu,pass_frozen x u y f hu fixed,ev] with a p g t
  exact fun h => zero_ne_one ((h (u a) p g).symm.trans t)

abbrev Tests (J : Type) := Finset (Rule J)
def sample (J : Type) := Ultrafilter.of (atTop : Filter (Tests J))

lemma alg_listed (x : Tests J → ℝ) (y : Tests J → J → ℝ)
    (alg : IsAlgebraic (Ground (sample J) y) (liftR (sample J) x)) :
    ∀ᶠ a in (sample J : Filter (Tests J)), listed a (y a) (x a) := by
  let w := sample J
  by_contra fail
  have no := Ultrafilter.eventually_not.mpr fail
  let z (a : Tests J) := if h : ∃ s, value (curve a (y a)) (x a,s) ≠ 0 then h.choose else 0
  have esc (F : Rule J) : ∀ᶠ a in (w : Filter (Tests J)),
      ¬detects (y a) (atPt (x a,z a)) F := by
    have hit : ∀ᶠ a in (w : Filter (Tests J)), F ∈ a :=
      ((eventually_ge_atTop ({F} : Tests J)).filter_mono
        (Ultrafilter.of_le atTop)).mono fun _ m => m (mem_singleton_self _)
    filter_upwards [no,hit] with a h hf
    obtain ⟨u,hu⟩ := not_forall.mp h
    have eq : value (curve a (y a)) (x a,z a) ≠ 0 := by
      have ex : ∃ s, value (curve a (y a)) (x a,s) ≠ 0 := ⟨u,hu⟩
      rw [show z a = ex.choose by simp only [z,dif_pos ex]]
      exact ex.choose_spec
    rintro ⟨nz,t⟩
    apply eq
    unfold value curve
    rw [map_prod]
    exact prod_eq_zero (mem_filter.mpr ⟨hf,nz⟩) t
  exact (independent_over _ _ esc).transcendental 0 alg

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.free_unlocked
#print axioms OrchardRoots.Shift.alg_listed
