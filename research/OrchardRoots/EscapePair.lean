import CubicWitness

/-!
# A finite cover detected by a generic pair

The exceptional records can use a bounded list of cubics in the first
point, or one bounded-degree equation in the first coordinates of the
two endpoints. The latter will cost only linearly many records.
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

variable {I : Type} {X : Set I} {m : ℕ}

def Cover (m : ℕ) (S : Set I) (p r : I → P) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ m ∧
    ∃ B : Finset Curve, B.card ≤ m ∧ (∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) ∧
      ∀ a ∈ S, value F ((p a).1,(r a).1) = 0 ∨ ∃ G ∈ B, value G (p a) = 0

def smallList (s : Tests) : Tests :=
  s.filter fun F => 0 < F.totalDegree ∧ F.totalDegree ≤ 3 ∧ spec F (cost s) ≠ 0

lemma small_bound (s : Tests) : (smallList s).card ≤ cost s := by
  have h (F) (hf : F ∈ smallList s) : 1 ≤ F.totalDegree := (Finset.mem_filter.mp hf).2.1
  calc
    _ = ∑ _ ∈ smallList s, 1 := by simp
    _ ≤ ∑ F ∈ smallList s, F.totalDegree := Finset.sum_le_sum h
    _ ≤ cost s := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

lemma select_pair (p r : I → P) (s : Tests) (h : ¬ Cover (cost s) X p r) :
    ∃ a ∈ X, ∀ F ∈ s, spec F (cost s) ≠ 0 →
      value (spec F (cost s)) ((p a).1,(r a).1) ≠ 0 ∧
      (F.totalDegree ≤ 3 → value (spec F (cost s)) (p a) ≠ 0) := by
  let T := s.filter fun F => spec F (cost s) ≠ 0
  let A := ∏ F ∈ T, spec F (cost s)
  let B := (smallList s).image fun F => spec F (cost s)
  have deg (F : Family) : (spec F (cost s)).totalDegree ≤ F.totalDegree :=
    Finset.sup_mono (support_map_subset (Pi.evalRingHom (fun _ : ℕ => ℝ) (cost s)) F)
  have nz : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => (Finset.mem_filter.mp h).2
  have small : A.totalDegree ≤ cost s := by
    refine (totalDegree_finsetProd T _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => deg i)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset ..))
  by_contra! bad
  refine h ⟨A,nz,small,B,Finset.card_image_le.trans (small_bound s),?_,?_⟩
  · intro G hG
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨_,_,sf,ng⟩ := Finset.mem_filter.mp hF
    exact ⟨ng,(deg F).trans sf⟩
  intro a ha
  obtain ⟨F,hF,nF,e⟩ := bad a ha
  by_cases v : value (spec F (cost s)) ((p a).1,(r a).1) = 0
  · left
    unfold value A
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hF,nF⟩) v
  obtain ⟨sd,hit⟩ := e v
  have pos : 0 < F.totalDegree := by
    by_contra! t
    have hz := totalDegree_eq_zero_iff_eq_C.mp ((deg F).trans t |>.antisymm (Nat.zero_le _))
    rw [hz] at hit nF
    simp only [value,eval_C] at hit
    exact nF (by rw [hit,map_zero])
  exact .inr ⟨_,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,pos,sd,nF⟩,rfl⟩,hit⟩

theorem escape_pair (p r : I → P) (S : ℕ → Set I)
    (h : ∀ m, ¬ Cover m (S m) p r) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      AssignPair Base (sample fun s => (p (a s)).1) (sample fun s => (r (a s)).1) ∧
      ¬ CubicAt Base (sample fun s => (p (a s)).1) (sample fun s => (p (a s)).2) := by
  choose a ha good using fun s => select_pair p r s (h (cost s))
  refine ⟨a,ha,?_,?_⟩
  · let x (s : Tests) := atPt ((p (a s)).1,(r (a s)).1)
    have ind : AlgebraicIndependent Base (fun i => sample fun s => x s i) := by
      refine algebraicIndependent_iff.mpr ?_
      intro F zero
      obtain ⟨F,rfl⟩ := map_surjective param onto F
      rw [pass x] at zero
      have he : ∀ᶠ s in along, eval (x s) (spec F (cost s)) = 0 :=
        (Germ.coe_eq (g := fun _ => 0)).mp zero
      ext m
      rw [coeff_map,coeff_zero]
      change sample (coeff m F ∘ cost) = sample (fun _ => 0)
      apply Germ.coe_eq.mpr
      filter_upwards [he,test F] with s hs hf
      have e : spec F (cost s) = 0 := by
        by_contra ns
        exact (good s F hf ns).1 hs
      have h' := congrArg (coeff m) e
      rw [spec,coeff_map,coeff_zero] at h'
      exact h'
    intro v w
    obtain ⟨H,hH⟩ := assign ind ![v,w]
    exact ⟨H,hH 0,hH 1⟩
  intro ca
  obtain ⟨F,sm,hf⟩ := pass_cubic ca
  obtain ⟨s,⟨ng,eg⟩,mem⟩ := (hf.and (test F)).exists
  exact (good s F mem ng).2 sm eg

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.escape_pair
