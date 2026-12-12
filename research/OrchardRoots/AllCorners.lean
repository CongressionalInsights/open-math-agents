import ThreeSamples
import CornerCover

/-!
# In the finite cover, every cubic accounts for all three actual marks
-/

namespace OrchardRoots.Local
open Motion Web Finset MvPolynomial Filter
open scoped Classical
noncomputable section

variable {I : Type} {X : Set I} {m : ℕ}

def AllOn (F : Curve) (p q r : P) :=
  value F p = 0 ∧ value F q = 0 ∧ value F r = 0

def JointCover (m : ℕ) (S : Set I) (p q r : I → P) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ m ∧
    ∃ B : Finset Curve, B.card ≤ m ∧ (∀ G ∈ B, G ≠ 0 ∧ G.totalDegree ≤ 3) ∧
      ∀ a ∈ S, value F ((p a).1,(r a).1) = 0 ∨ ∃ G ∈ B, AllOn G (p a) (q a) (r a)

lemma select_joint (p q r : I → P) (s : Tests) (h : ¬ JointCover (cost s) X p q r) :
    ∃ a ∈ X, ∀ F ∈ s, spec F (cost s) ≠ 0 →
      value (spec F (cost s)) ((p a).1,(r a).1) ≠ 0 ∧
      (F.totalDegree ≤ 3 → ¬ AllOn (spec F (cost s)) (p a) (q a) (r a)) := by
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
    have hh := hit.1
    rw [hz] at hh nF
    simp only [value,eval_C] at hh
    exact nF (by rw [hh,map_zero])
  exact .inr ⟨_,Finset.mem_image.mpr ⟨F,Finset.mem_filter.mpr ⟨hF,pos,sd,nF⟩,rfl⟩,hit⟩

theorem escape_common (p q r : I → P) (S : ℕ → Set I)
    (h : ∀ m, ¬ JointCover m (S m) p q r) :
    ∃ a : Tests → I, (∀ s, a s ∈ S (cost s)) ∧
      AssignPair Base (sample fun s => (p (a s)).1) (sample fun s => (r (a s)).1) ∧
      ¬ Simul Base (sample fun s => (p (a s)).1) (sample fun s => (p (a s)).2)
        (sample fun s => (q (a s)).1) (sample fun s => (q (a s)).2)
        (sample fun s => (r (a s)).1) (sample fun s => (r (a s)).2) := by
  choose a ha good using fun s => select_joint p q r s (h (cost s))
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
  obtain ⟨F,sm,hf⟩ := pass_all ca
  obtain ⟨s,⟨ng,eg⟩,mem⟩ := (hf.and (test F)).exists
  exact (good s F mem ng).2 sm eg

private lemma infinite_tip {k : ℕ} (P Q R D B : ℕ → Curve)
    (hp : ∀ n, (P n).totalDegree ≤ k) (hq : ∀ n, (Q n).totalDegree ≤ k)
    (hr : ∀ n, (R n).totalDegree ≤ k) (hd : ∀ n, (D n).totalDegree ≤ k)
    (hb : ∀ n, (B n).totalDegree ≤ k) (w z : ℕ → Mark ℝ) (i j : ℕ → ℝ)
    (a : Tests → Tip)
    (ha : ∀ s, a s ∈ tips (P (cost s)) (Q (cost s)) (R (cost s)) (D (cost s)) (B (cost s))
      (w (cost s)) (z (cost s)) (i (cost s)) (j (cost s)))
    (x : AssignPair Base (takeMark fun s => (a s).p).1.1 (takeMark fun s => (a s).r).1.1) :
    Simul Base (takeMark fun s => (a s).p).1.1 (takeMark fun s => (a s).p).1.2
      (takeMark fun s => (a s).q).1.1 (takeMark fun s => (a s).q).1.2
      (takeMark fun s => (a s).r).1.1 (takeMark fun s => (a s).r).1.2 := by
  have c : Corner (takeMark fun s => (a s).p) (takeMark fun s => (a s).q)
      (takeMark fun s => (a s).r) (takeMark fun s => (a s).d) (takeMark fun s => (a s).b)
      (takeMark (w ∘ cost)) (takeMark (z ∘ cost)) (sample fun s => (a s).s)
      (sample fun s => (a s).t) (sample (i ∘ cost)) (sample (j ∘ cost)) :=
    across_corner fun s => (ha s).1
  exact corner_all c x (guide P hp fun s => (ha s).2.1) (guide Q hq fun s => (ha s).2.2.1)
    (guide R hr fun s => (ha s).2.2.2.1) (guide D hd fun s => (ha s).2.2.2.2.1)
    (guide B hb fun s => (ha s).2.2.2.2.2) (quiet_const w) (quiet_const z)
    (fixed_sample i) (fixed_sample j)

private lemma from_escape {k : ℕ} (P Q R D B : ℕ → Curve)
    (hp : ∀ n, (P n).totalDegree ≤ k) (hq : ∀ n, (Q n).totalDegree ≤ k)
    (hr : ∀ n, (R n).totalDegree ≤ k) (hd : ∀ n, (D n).totalDegree ≤ k)
    (hb : ∀ n, (B n).totalDegree ≤ k) (w z : ℕ → Mark ℝ) (i j : ℕ → ℝ)
    (H : ∀ m, ¬JointCover m
      (tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m))
      (fun a => a.p.1) (fun a => a.q.1) (fun a => a.r.1)) : False := by
  obtain ⟨a,ha,x,nc⟩ :=
    escape_common (fun a : Tip => a.p.1) (fun a => a.q.1) (fun a => a.r.1) (fun m => tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m)) H
  exact nc (infinite_tip P Q R D B hp hq hr hd hb w z i j a ha x)

theorem three_corners (k : ℕ) : ∃ m : ℕ, ∀ P Q R D B : Curve,
    P.totalDegree ≤ k → Q.totalDegree ≤ k → R.totalDegree ≤ k →
    D.totalDegree ≤ k → B.totalDegree ≤ k →
    ∀ (w z : Mark ℝ) (i j : ℝ),
      JointCover m (tips P Q R D B w z i j) (fun a => a.p.1) (fun a => a.q.1) (fun a => a.r.1) := by
  by_contra! h
  choose P Q R D B hp hq hr hd hb w z i j H using h
  exact from_escape P Q R D B hp hq hr hd hb w z i j H

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.three_corners
