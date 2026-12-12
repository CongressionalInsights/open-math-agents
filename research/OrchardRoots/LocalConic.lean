import TwoCurves
import Endpoint

/-!
# Eliminating the global cubic-avoidance assumption in the pivot test
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section


variable {F G : Curve} {S : Finset P} {k : ℕ}

lemma linear_bound (cap : Capped S k) (hk : 0 < k) (nf : F ≠ 0) (fd : F.totalDegree ≤ 1)
    (van : ∀ a ∈ S, value F a = 0) : S.card ≤ k := by
  by_cases h : 1 < S.card
  · obtain ⟨x,hx,z,hz,ne⟩ := one_lt_card.mp h
    obtain ⟨t,nt,rfl⟩ := unique_line ne nf fd (van x hx) (van z hz)
    refine cap S Subset.rfl x (z-x) fun a ha => det_line ne ?_
    rw [← edge_value]
    have e := van a ha
    unfold value at *
    rw [map_mul,eval_C] at e
    exact (mul_eq_zero.mp e).resolve_left nt
  omega

lemma const_unit (nf : F ≠ 0) (fd : F.totalDegree = 0) : IsUnit F := by
  have e : F = C (coeff 0 F) := by
    ext m
    rw [coeff_C]
    split
    · next e => rw [e]
    next h =>
      by_contra ne
      have w := (totalDegree_eq_zero_iff _ F).mp fd m (mem_support_iff.mpr ne)
      exact h (by ext i; simp [w i])
  have nz : coeff 0 F ≠ 0 := fun h => nf (e.trans (by rw [h,map_zero]))
  exact e.symm ▸ (isUnit_iff_ne_zero.mpr nz).map (C : ℝ →+* Curve)

lemma cap_subset (cap : Capped S k) {T : Finset P} (sub : T ⊆ S) : Capped T k :=
  fun U h => cap U (h.trans sub)

lemma many_conic (cap : Capped S k) (hk : 0 < k) (nf : F ≠ 0) (fd : F.totalDegree ≤ 2)
    (van : ∀ a ∈ S, value F a = 0) (many : 2*k < S.card) : Irreducible F := by
  refine ⟨?_,?_⟩
  · obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    intro u
    exact (u.map (eval (atPt p))).ne_zero (van _ hp)
  intro L R e
  subst F
  have nl := left_ne_zero_of_mul nf
  have nr := right_ne_zero_of_mul nf
  by_cases a : L.totalDegree = 0
  · exact Or.inl (const_unit nl a)
  by_cases b : R.totalDegree = 0
  · exact Or.inr (const_unit nr b)
  rw [totalDegree_mul_of_isDomain nl nr] at fd
  have c : S.card ≤ k+k := by
    apply two_cases (fun p => value L p = 0)
    · exact fun T t h => linear_bound (cap_subset cap t) hk nl (by omega) h
    intro T t h
    apply linear_bound (cap_subset cap t) hk nr (by omega)
    intro p hp
    have v := van p (t hp)
    unfold value at v
    rw [map_mul] at v
    exact (mul_eq_zero.mp v).resolve_left (h p hp)
  omega

lemma through_fixed (cap : Capped S k) (hk : 0 < k) (fd : F.totalDegree ≤ 2)
    (gd : G.totalDegree ≤ 6) (fv : ∀ y ∈ S, value F y = 0)
    (gv : ∀ y ∈ S, value G y = 0) (n : 2*k+12 < S.card)
    {x : P} (fx : value F x = 0) (gx : value G x ≠ 0) : F = 0 := by
  by_contra nf
  have irr := many_conic cap hk nf fd fv (by omega)
  have bad : ¬ F ∣ G := fun d => gx (value_of_dvd d fx)
  have h := (bezout irr bad fv gv).trans (Nat.mul_le_mul fd gd)
  omega

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.through_fixed
