import MobileCurves
import SameTriples

/-!
# A cubic on the original collinear triples from pointwise freedom of motion
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial Web
open scoped Classical
noncomputable section


variable {A : Finset P} {L : Latin} {S T : Finset Triple} {k : ℕ}

def row (a : Triple) := a.1
def pivot (a : Triple) := a.2.1
def col (a : Triple) := a.2.2

lemma from_planar (p : Energy.Planar A k L) (sub : S ⊆ L.T) :
    Records A S row pivot col := by
  refine ⟨fun a h => ((p.valid a (sub h)).2.1 0).1,fun a h => ((p.valid a (sub h)).2.1 1).1,
    fun a h => ((p.valid a (sub h)).2.1 2).1,?_,?_,?_,?_⟩
  · exact fun a h => (p.valid a (sub h)).1.ne (show (0:Fin 3) ≠ 2 by decide)
  · exact fun a h => (p.valid a (sub h)).1.ne (show (2:Fin 3) ≠ 1 by decide)
  · intro a ha
    rw [Set.pair_comm]
    exact p.col a (sub ha)
  intro a ha b hb e
  obtain ⟨l,t⟩ : a.1 = b.1 ∧ a.2.2 = b.2.2 := Prod.mk.inj e
  have w : (a.1,a.2.1,a.2.2) ∈ L.T := sub ha
  rw [l,t] at w
  exact Prod.ext l (Prod.ext (L.xz _ _ _ _ w (sub hb)) t)

lemma holds_mono (s : T ⊆ S) {n : ℕ} {c : ℝ} (h : Local.Holds T n c) : Local.Holds S n c := by
  obtain ⟨F,nf,fd,w⟩ := h
  exact ⟨F,nf,fd,w.trans (by exact_mod_cast card_le_card (filter_subset_filter (Local.full F) s))⟩

theorem mobile_cubic (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {A : Finset P} {L : Latin} {S : Finset Triple},
      N ≤ A.card → Energy.Planar A k L → S ⊆ L.T →
      (∀ a ∈ S, Mobile S row pivot col a.1) → δ*(A.card:ℝ)^2 ≤ S.card →
      Local.Holds S A.card c := by
  obtain ⟨C,cp,fromReal⟩ := reciprocal_budget δ hd
  obtain ⟨D,N,dp,get⟩ := mobile_curves k C hk cp
  have d : 0 < (D:ℝ) := by exact_mod_cast dp
  obtain ⟨c,pc,M,finish⟩ := Local.same_triples k 6 hk (D:ℝ)⁻¹ (by positivity)
  refine ⟨c,pc,max N M,?_⟩
  intro A L S big p sub free mass
  obtain ⟨sn,sm⟩ := max_le_iff.mp big
  obtain ⟨V,vs,q,F,G,nf,ng,fd,gd,van⟩ := get sn le_rfl (capped_of_green p.cap)
    (from_planar p sub) free (fromReal _ _ mass)
  exact holds_mono vs (finish sm p (vs.trans sub) ((inv_mul_le_iff₀ d).mpr
    (by exact_mod_cast q)) nf ng fd gd van)

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.mobile_cubic
