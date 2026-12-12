import Infinitesimal

/-!
# Choosing a point generic over varying coefficients

Suppose that for every d we can choose a sample whose designated pair
of coordinates escapes every nonzero real polynomial of degree at most d.
The sample can depend on d. The field of coefficients in the conclusion
contains *all* sequences of parameters that depend only on d. The chosen
pair is algebraically independent over that field.
-/

namespace OrchardRoots.Motion
open MvPolynomial Filter
open scoped Classical
noncomputable section

abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev Family := MvPolynomial (Fin 2) (ℕ → ℝ)

def spec (p : Family) (n : ℕ) : Curve :=
  MvPolynomial.map (Pi.evalRingHom (fun _ : ℕ => ℝ) n) p

def cost (s : Finset Family) := ∑ p ∈ s, p.totalDegree

lemma select_point {X : Type} (S : ℕ → Set X) (x : X → Fin 2 → ℝ)
    (esc : ∀ n, ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, eval (x t) F ≠ 0) (s : Finset Family) :
    ∃ t ∈ S (cost s), ∀ p ∈ s, spec p (cost s) ≠ 0 →
      eval (x t) (spec p (cost s)) ≠ 0 := by
  let T := s.filter fun p => spec p (cost s) ≠ 0
  let F := ∏ p ∈ T, spec p (cost s)
  have nz : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : F.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    calc
      _ ≤ ∑ p ∈ T, p.totalDegree := by
        exact Finset.sum_le_sum fun p _ => Finset.sup_mono
          (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) p)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
  obtain ⟨t,ht,e⟩ := esc _ F nz small
  unfold F at e
  rw [map_prod] at e
  exact ⟨t,ht,fun p hp hn => Finset.prod_ne_zero_iff.mp e p
    (Finset.mem_filter.mpr ⟨hp,hn⟩)⟩

abbrev Tests := Finset Family

def observer : Ultrafilter Tests := Ultrafilter.of atTop

abbrev along : Filter Tests := (observer : Ultrafilter Tests)

abbrev Limit := Germ along ℝ

def sample (f : Tests → ℝ) : Limit := Germ.ofFun f


def coeffField : Subfield Limit where
  carrier := Set.range fun f : ℕ → ℝ => sample (f ∘ cost)
  zero_mem' := ⟨0,rfl⟩
  one_mem' := ⟨1,rfl⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f+g,rfl⟩
  mul_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨f*g,rfl⟩
  neg_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨-f,rfl⟩
  inv_mem' := by rintro _ ⟨f,rfl⟩; exact ⟨f⁻¹,rfl⟩

def param : (ℕ → ℝ) →+* coeffField where
  toFun f := ⟨sample (f ∘ cost),f,rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma onto : Function.Surjective param := by
  rintro ⟨_,f,rfl⟩
  exact ⟨f,rfl⟩

lemma test (p : Family) : ∀ᶠ s in along, p ∈ s :=
  (eventually_ge_atTop ({p} : Finset Family)).filter_mono
    (Ultrafilter.of_le atTop) |>.mono fun _ h => h (Finset.mem_singleton_self p)

lemma pass (x : Tests → Fin 2 → ℝ) (p : Family) :
    aeval (fun i => sample fun s => x s i) (MvPolynomial.map param p) =
    sample fun s => eval (x s) (spec p (cost s)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C, aeval_C, spec, eval_C]; rfl
  | add p q hp hq => simp only [spec, map_add, hp, hq]; rfl
  | mul_X p i h => simp only [spec, map_mul, map_X, aeval_X, eval_X, h]; rfl

lemma generic {X : Type} (S : ℕ → Set X) (x : X → Fin 2 → ℝ)
    (esc : ∀ n, ∀ F : Curve, F ≠ 0 → F.totalDegree ≤ n →
      ∃ t ∈ S n, eval (x t) F ≠ 0) :
    ∃ y : Tests → X, (∀ s, y s ∈ S (cost s)) ∧
      AlgebraicIndependent (↥coeffField) (fun i => sample fun s => x (y s) i) := by
  choose y hy good using select_point S x esc
  refine ⟨y,hy,algebraicIndependent_iff.mpr ?_⟩
  intro F zero
  obtain ⟨p,rfl⟩ := map_surjective param onto F
  rw [pass (fun s => x (y s))] at zero
  have he : ∀ᶠ s in along, eval (x (y s)) (spec p (cost s)) = 0 :=
    (Germ.coe_eq (g := fun _ => 0)).mp zero
  ext m
  rw [coeff_map, coeff_zero]
  change sample (coeff m p ∘ cost) = sample (fun _ => 0)
  apply Germ.coe_eq.mpr
  filter_upwards [he, test p] with s hs hp
  have ez := not_ne_iff.mp (mt (good s p hp) (not_not.mpr hs))
  have h := congrArg (coeff m) ez
  rw [spec,coeff_map,coeff_zero] at h
  exact h

end
end OrchardRoots.Motion

#print axioms OrchardRoots.Motion.generic
