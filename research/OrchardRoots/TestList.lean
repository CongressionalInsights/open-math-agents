import FrozenMotion

/-!
# A curve determined by scalar parameters alone, uniform across all bounded samples
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

variable {I J A : Type} {w : Ultrafilter A}

def TestList (D : Finset (Rule J)) (M : ℕ) :=
  ∀ (I : Type) [Fintype I], Fintype.card I ≤ M →
    ∀ (x : I → P) (y : J → ℝ) (i : I), ¬Available x y i →
      ∃ F ∈ D, detects y (atPt (x i)) F

lemma Available.pull {K : Type} {x : K → P} {y : J → ℝ} {i : I} (f : I → K)
    (h : Available x y (f i)) : Available (x ∘ f) y i := by
  intro v
  obtain ⟨u,p,g,e⟩ := h v
  exact ⟨u ∘ f,fun a b c => p (f a) (f b) (f c),fun a => g (f a),e⟩

theorem universal_list (J : Type) [Finite J] (M : ℕ) :
    ∃ D : Finset (Rule J), TestList D M := by
  choose B h using finite_rules (Fin M) J
  refine ⟨univ.biUnion B,?_⟩
  intro I _ n x y i bad
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (n.trans_eq (Fintype.card_fin M).symm)
  let z : Fin M → P := Function.extend f x 0
  have eq : z ∘ f = x := funext (fun a => f.injective.extend_apply x 0 a)
  have no : ¬Available z y (f i) := fun m => bad (eq ▸ m.pull (i := i) f)
  obtain ⟨F,hf,t⟩ := h (f i) z y no
  exact ⟨F,mem_biUnion.mpr ⟨f i,mem_univ _,hf⟩,by rwa [←eq]⟩

def degree (D : Finset (Rule J)) := ∑ F ∈ D, F.totalDegree

def curve (D : Finset (Rule J)) (y : J → ℝ) :=
  ∏ F ∈ D.filter (fun F => specialize y F ≠ 0), specialize y F

lemma curve_ne (D : Finset (Rule J)) (y : J → ℝ) : curve D y ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ h => (mem_filter.mp h).2)

lemma curve_degree (D : Finset (Rule J)) (y : J → ℝ) : (curve D y).totalDegree ≤ degree D := by
  let T := D.filter (fun F => specialize y F ≠ 0)
  refine (totalDegree_finsetProd T (specialize y)).trans ?_
  calc
    _ ≤ ∑ F ∈ T, F.totalDegree := sum_le_sum (fun F _ =>
      Finset.sup_mono (support_map_subset (aeval (R := ℚ) y).toRingHom F))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

theorem TestList.covers {D : Finset (Rule J)} {M : ℕ}
    (d : TestList D M) [Fintype I] (n : Fintype.card I ≤ M)
    {x : I → P} {y : J → ℝ} {i : I} (bad : ¬Available x y i) :
    value (curve D y) (x i) = 0 := by
  obtain ⟨F,m,h,v⟩ := d I n x y i bad
  unfold value curve
  rw [map_prod]
  exact prod_eq_zero (mem_filter.mpr ⟨m,h⟩) v

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.universal_list
#print axioms OrchardRoots.Freeze.TestList.covers
