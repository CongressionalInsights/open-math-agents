import LimitStatus
import PointList

/-!
# Uniform rules and simultaneous escape from any prescribed lists
-/

namespace OrchardRoots.Shift
open Filter Finset
open scoped Topology
open scoped Classical
noncomputable section

open Motion Balance Freeze

variable {A J I : Type} {w : Ultrafilter A}

abbrev Avoid (I : Type) := I → Fin 2 → Fin 6 → ℝ

def Moves (D : Tests J) (x : I → P) (y : J → ℝ) (R : Avoid I) (z : Coord I ℝ) :=
  Shape (view x) z ∧
  (∀ i b, Locked x y i b → z i b = view x i b) ∧
  (∀ i b, (z i b = view x i b ∧ listed D y (view x i b)) ∨
    (z i b ≠ view x i b ∧ ∀ j, z i b ≠ R i b j))

theorem pass_move [Finite I] [Finite J] (x : Tests J → I → P)
    (y : Tests J → J → ℝ) (R : Tests J → Avoid I) :
    ∃ a z, Moves a (x a) (y a) (R a) z := by
  let u := sample J
  let X := fun a => view (x a)
  let W := fun i b (j : Option (Fin 6)) => match j with
    | none => lift u X i b
    | some k => liftR u (fun a => R a i b k)
  obtain ⟨v,col,fixed,diff⟩ :=
    actual_shift (Ground u y) (ultra_ivt real_ivt u) (lift u X) W
  obtain ⟨z,e⟩ := represent_coords v
  rw [←e] at col fixed diff
  have gl : ∀ᶠ a in (u : Filter (Tests J)), ∀ i b, Locked (x a) (y a) i b →
      z a i b = X a i b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    by_cases h : IsAlgebraic (Ground u y) (lift u X i b)
    · exact (Germ.coe_eq.mp (fixed i b h)).mono fun _ eq _ => eq
    exact (free_unlocked x y i b h).mono fun _ no l => (no l).elim
  have move : ∀ᶠ a in (u : Filter (Tests J)), ∀ i b,
      (z a i b = X a i b ∧ listed a (y a) (X a i b)) ∨
        (z a i b ≠ X a i b ∧ ∀ j, z a i b ≠ R a i b j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    by_cases h : IsAlgebraic (Ground u y) (lift u X i b)
    · exact ((Germ.coe_eq.mp (fixed i b h)).and (alg_listed (fun a => X a i b) y h)).mono
        fun _ both => Or.inl both
    have ne : ∀ᶠ a in (u : Filter (Tests J)), ∀ j, z a i b ≠ R a i b j :=
      eventually_all.mpr fun j =>
        Ultrafilter.eventually_not.mpr fun hh => diff i b h (some j) (Germ.coe_eq.mpr hh)
    have ch : ∀ᶠ a in (u : Filter (Tests J)), z a i b ≠ X a i b :=
      Ultrafilter.eventually_not.mpr fun hh => diff i b h none (Germ.coe_eq.mpr hh)
    exact (ch.and ne).mono fun _ t => Or.inr t
  obtain ⟨a,g⟩ := ((pass_shape col).and (gl.and move)).exists
  exact ⟨a,z a,g⟩

theorem escape_rules (I J : Type) [Finite I] [Finite J] :
    ∃ D : Tests J, ∀ x : I → P, ∀ y : J → ℝ, ∀ R : Avoid I,
      ∃ z, Moves D x y R z := by
  by_contra! no
  choose x y R h using no
  obtain ⟨a,z,m⟩ := pass_move x y R
  exact h a z m

end
end OrchardRoots.Shift

#print axioms OrchardRoots.Shift.escape_rules
