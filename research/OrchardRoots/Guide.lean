import TangentWeb
import Constants
import DegreeOne

/-!
# Normals of sample points on a bounded-degree family of curves
-/

namespace OrchardRoots.Web
open Motion Filter MvPolynomial
open scoped Classical
noncomputable section

lemma fixed_support (d : ℕ) : ∃ S : Finset (Fin 2 →₀ ℕ), ∀ f : Curve,
    f.totalDegree ≤ d → f.support ⊆ S := by
  let A := Finset.range (d+1)
  refine ⟨(A ×ˢ A).image fun w => Finsupp.single 0 w.1 + Finsupp.single 1 w.2,?_⟩
  intro f small m hm
  have h := (le_totalDegree hm).trans small
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  refine Finset.mem_image.mpr ⟨(m 0,m 1),?_,?_⟩
  · simp only [Finset.mem_product,A,Finset.mem_range]
    omega
  ext i
  fin_cases i <;> simp

theorem lift_curves {d : ℕ} (f : ℕ → Curve) (e : ∀ n, (f n).totalDegree ≤ d) :
    ∃ F : Family, ∀ n, spec F n = f n := by
  obtain ⟨S,hS⟩ := fixed_support d
  refine ⟨∑ m ∈ S, monomial m (fun n => coeff m (f n)),?_⟩
  intro n
  ext m
  simp only [spec,coeff_map,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
  by_cases h : m ∈ S
  · simp [h]
  have g := notMem_support_iff.mp (mt (@hS (f n) (e n) m) h)
  simp [h,g]

def mark (F : Curve) (p : P) : Mark ℝ :=
  (p,(value (pderiv 0 F) p,value (pderiv 1 F) p))

def meets (F : Curve) (p : Mark ℝ) := value F p.1 = 0 ∧ p = mark F p.1

def takeMark (p : Tests → Mark ℝ) : Mark Limit :=
  ((sample fun s => (p s).1.1,sample fun s => (p s).1.2),
    (sample fun s => (p s).2.1,sample fun s => (p s).2.2))

lemma quiet_const (p : ℕ → Mark ℝ) (H : Derivation Base Limit Limit) :
    Quiet H (takeMark (p ∘ cost)) :=
  ⟨⟨fixed_sample (fun n => (p n).1.1) H,fixed_sample (fun n => (p n).1.2) H⟩,
    fixed_sample (fun n => (p n).2.1) H,fixed_sample (fun n => (p n).2.2) H⟩

def observe (p : Tests → Mark ℝ) (f : Family) :=
  sample fun s => value (spec f (cost s)) (p s).1

lemma chain (p : Tests → Mark ℝ) (f : Family) (H : Derivation Base Limit Limit) :
    H (observe p f) =
      observe p (pderiv 0 f) * H (takeMark p).1.1 +
      observe p (pderiv 1 f) * H (takeMark p).1.2 := by
  have zero : observe p 0 = 0 := by simp [observe,spec,value]; rfl
  have add (a b : Family) : observe p (a+b) = observe p a + observe p b := by
    simp only [observe,spec,value,map_add]
    rfl
  have mul (a b : Family) : observe p (a*b) = observe p a * observe p b := by
    simp only [observe,spec,value,map_mul]
    rfl
  have one : observe p 1 = 1 := by simp only [observe,spec,value,map_one]; rfl
  have x0 : observe p (X 0) = (takeMark p).1.1 := by
    simp [observe,spec,value,atPt,takeMark]
  have x1 : observe p (X 1) = (takeMark p).1.2 := by
    simp [observe,spec,value,atPt,takeMark]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C,pderiv_C,zero,zero_mul,zero_mul,zero_add]
    have h : observe p (C a) = sample (a ∘ cost) := by
      simp [observe,spec,value,Function.comp_def]
    rw [h]
    exact fixed_sample a H
  | add a b ha hb =>
    simp only [map_add,add,ha,hb]
    ring
  | mul_X a i h =>
    fin_cases i <;>
      simp only [Fin.zero_eta,Fin.mk_one,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),add,mul,x0,x1,one,zero,Derivation.leibniz,
        smul_eq_mul,h] <;> ring

theorem guide {d : ℕ} (f : ℕ → Curve) (small : ∀ n, (f n).totalDegree ≤ d)
    {p : Tests → Mark ℝ} (on : ∀ s, meets (f (cost s)) (p s)) :
    Guided Base (takeMark p) := by
  obtain ⟨F,h⟩ := lift_curves f small
  have eq : observe p F = 0 := by
    apply (Germ.coe_eq (g := fun _ => 0)).mpr
    exact Eventually.of_forall fun s => by simp only [h]; exact (on s).1
  have fst : (takeMark p).2.1 = observe p (pderiv 0 F) := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    have e := congrArg (fun v : Mark ℝ => v.2.1) (on s).2
    simp only [← h,mark,spec,pderiv_map] at e
    exact e
  have snd : (takeMark p).2.2 = observe p (pderiv 1 F) := by
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun s => ?_
    have e := congrArg (fun v : Mark ℝ => v.2.2) (on s).2
    simp only [← h,mark,spec,pderiv_map] at e
    exact e
  constructor
  · intro H
    rw [fst,snd,← chain,eq,map_zero]
  intro H hp
  refine ⟨hp,?_,?_⟩
  · rw [fst,chain,hp.1,hp.2,mul_zero,mul_zero,zero_add]
  rw [snd,chain,hp.1,hp.2,mul_zero,mul_zero,zero_add]

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.guide
