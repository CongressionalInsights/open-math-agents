import EscapePair
import Guide

/-!
# A uniform finite exceptional set for balanced corners
-/

namespace OrchardRoots.Web
open Motion Filter
open scoped Classical
noncomputable section

variable {p q r : Tests → Mark ℝ} {s t : Tests → ℝ}

lemma across_eq {x y : Tests → ℝ} (e : ∀ i, x i = y i) : sample x = sample y :=
  Germ.coe_eq.mpr (Eventually.of_forall e)

lemma across_ne {x y : Tests → ℝ} (e : ∀ i, x i ≠ y i) : sample x ≠ sample y := by
  intro g
  obtain ⟨i,h⟩ := (Germ.coe_eq.mp g).exists
  exact e i h

lemma across_nz {x : Tests → ℝ} (e : ∀ i, x i ≠ 0) : sample x ≠ 0 :=
  across_ne (y := fun _ => 0) e

lemma across_join (a : ∀ i, Join (p i) (q i) (r i)) :
    Join (takeMark p) (takeMark q) (takeMark r) :=
  ⟨across_eq (x := fun i => area (p i) (q i) (r i)) (y := fun _ => 0) (fun i => (a i).inc),
    across_ne (x := fun i => (p i).1.1) (y := fun i => (q i).1.1) (fun i => (a i).pq),
    across_ne (x := fun i => (p i).1.1) (y := fun i => (r i).1.1) (fun i => (a i).pr),
    across_ne (x := fun i => (q i).1.1) (y := fun i => (r i).1.1) (fun i => (a i).qr),
    across_nz (x := fun i => pitch (p i) (q i) (r i)) (fun i => (a i).left),
    across_nz (x := fun i => pitch (q i) (p i) (r i)) (fun i => (a i).center),
    across_nz (x := fun i => pitch (r i) (q i) (p i)) (fun i => (a i).right)⟩

lemma across_match (a : ∀ i, Match (p i) (q i) (r i) (s i) (t i)) :
    Match (takeMark p) (takeMark q) (takeMark r) (sample s) (sample t) :=
  across_eq (x := fun i => pitch (p i) (q i) (r i) * s i)
    (y := fun i => pitch (r i) (q i) (p i) * t i) a

lemma across_corner {d b w z : Tests → Mark ℝ} {x y : Tests → ℝ}
    (a : ∀ i, Corner (p i) (q i) (r i) (d i) (b i) (w i) (z i) (s i) (t i) (x i) (y i)) :
    Corner (takeMark p) (takeMark q) (takeMark r) (takeMark d) (takeMark b)
      (takeMark w) (takeMark z) (sample s) (sample t) (sample x) (sample y) :=
  ⟨across_join (fun i => (a i).base),across_join (fun i => (a i).west),
    across_join (fun i => (a i).east),across_nz (fun i => (a i).ns),
    across_nz (fun i => (a i).nt),across_match (fun i => (a i).agree),
    across_match (fun i => (a i).left),across_match (fun i => (a i).right)⟩

structure Tip where
  p : Mark ℝ
  q : Mark ℝ
  r : Mark ℝ
  d : Mark ℝ
  b : Mark ℝ
  s : ℝ
  t : ℝ

def tips (P Q R D B : Curve) (w z : Mark ℝ) (i j : ℝ) : Set Tip :=
  {a | Corner a.p a.q a.r a.d a.b w z a.s a.t i j ∧
    meets P a.p ∧ meets Q a.q ∧ meets R a.r ∧ meets D a.d ∧ meets B a.b}

theorem cover_corners (k : ℕ) : ∃ m : ℕ, ∀ P Q R D B : Curve,
    P.totalDegree ≤ k → Q.totalDegree ≤ k → R.totalDegree ≤ k →
    D.totalDegree ≤ k → B.totalDegree ≤ k →
    ∀ (w z : Mark ℝ) (i j : ℝ),
      Cover m (tips P Q R D B w z i j) (fun a => a.p.1) (fun a => a.r.1) := by
  by_contra! h
  choose P Q R D B hp hq hr hd hb w z i j H using h
  obtain ⟨a,ha,x,nc⟩ :=
    escape_pair _ _ (fun m => tips (P m) (Q m) (R m) (D m) (B m) (w m) (z m) (i m) (j m)) H
  have c : Corner (takeMark fun s => (a s).p) (takeMark fun s => (a s).q)
      (takeMark fun s => (a s).r) (takeMark fun s => (a s).d) (takeMark fun s => (a s).b)
      (takeMark (w ∘ cost)) (takeMark (z ∘ cost)) (sample fun s => (a s).s)
      (sample fun s => (a s).t) (sample (i ∘ cost)) (sample (j ∘ cost)) :=
    across_corner fun s => (ha s).1
  exact nc (c.cubic x (guide P hp fun s => (ha s).2.1) (guide Q hq fun s => (ha s).2.2.1)
    (guide R hr fun s => (ha s).2.2.2.1) (guide D hd fun s => (ha s).2.2.2.2.1)
    (guide B hb fun s => (ha s).2.2.2.2.2) (quiet_const w) (quiet_const z)
    (fixed_sample i) (fixed_sample j))

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.cover_corners
