import OrderSign
import CrossTest

/-!
# Separated contacts are ordered in two coordinates
-/

namespace OrchardRoots.Glass
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Zone (Good Wires relative relative_value)
open Broad (seen along along_paint)
open Belt (dist triangle paint spot)
open OrchardRoots.Flow (visible)
open Spacing (join time tie)
open scoped symmDiff

variable {S A B X Y W : Finset ℝ²} {p q a c : ℝ²}
  {h b s t u v w z r : ℝ} {d n m H L R J M K C N : ℕ}
  {P Q : Finset (ℝ² × ℝ²)} {I : Finset ℝ}

def rate (h : ℝ) (a p : ℝ²) := ((relative h 1 a).speed p)⁻¹

lemma rate_inj (g : Good S h) (a : ℝ²) : Set.InjOn (rate h a) ↑S := by
  intro p ep q eq e
  exact Zone.relative_inj g one_ne_zero a ep eq (inv_injective e)

lemma step_time (g : Good S h) (ep : p ∈ S) (ea : a ∈ S) (ne : p ≠ a)
    (s : ℝ) : s = time h p a + rate h a p * (relative h 1 a).value p s := by
  let f := relative h 1 a
  have n : f.speed p ≠ 0 := by
    change 1 * (coord h (chart p) - coord h (chart a)) ≠ 0
    rw [one_mul,sub_ne_zero]
    exact fun e => ne (g.injective ep ea e)
  have e : f.value p (time h p a) = 0 := by
    rw [show f = relative h 1 a from rfl,relative_value,tie g ep ea ne,sub_self,mul_zero]
  change s = time h p a + (f.speed p)⁻¹ * f.value p s
  rw [add_comm,←sub_eq_iff_eq_add]
  apply mul_left_cancel₀ n
  rw [←mul_assoc,mul_inv_cancel₀ n,one_mul]
  unfold Zone.Wires.value at e ⊢
  linarith

def faces (f : Wires ℝ²) (p q : ℝ²) (s t w : ℝ) :=
  splitAt w (f.value p s) ∧ splitAt w (f.value q t)

lemma ordered_face {i j x y : ℝ}
    (f : i + x*w = j + y*w) (e : splitAt w v) (k : splitAt w z)
    (a : bounds i u j) (r : bounds x b y) :
    (i+x*v ≤ u+b*v ∧ u+b*z ≤ j+y*z) ∨
    (j+y*z ≤ u+b*z ∧ u+b*v ≤ i+x*v) := by
  have first {i j x y v z : ℝ} (f : i + x*w = j + y*w)
      (e : splitAt w v) (k : splitAt w z)
      (l : i ≤ u) (h : u ≤ j) (r : bounds x b y) :
      i+x*v ≤ u+b*v ∧ u+b*z ≤ j+y*z := by
    have d : 0 ≤ (x-y)*w := by linarith
    rcases e with ⟨n,p⟩|⟨n,p⟩
    · have q : 0 < z := Or.resolve_right k (fun c => n.not_ge c.1.le) |>.2
      have j : x ≤ y := sub_nonpos.mp (nonpos_of_mul_nonneg_left d n)
      obtain ⟨l',h'⟩ : x ≤ b ∧ b ≤ y := by unfold bounds at r;grind
      exact ⟨add_le_add l (mul_le_mul_of_nonneg_right l' p.le),
        add_le_add h (mul_le_mul_of_nonneg_right h' q.le)⟩
    have q : z < 0 := Or.resolve_left k (fun c => n.not_ge c.1.le) |>.2
    have j : y ≤ x := sub_nonneg.mp (nonneg_of_mul_nonneg_left d n)
    obtain ⟨l',h'⟩ : y ≤ b ∧ b ≤ x := by unfold bounds at r;grind
    exact ⟨add_le_add l (mul_le_mul_of_nonpos_right h' p.le),
      add_le_add h (mul_le_mul_of_nonpos_right l' q.le)⟩
  rcases a with g|g
  · exact Or.inl (first f e k g.1 g.2 r)
  exact Or.inr (first f.symm k e g.1 g.2 r.flip)

lemma face_near (g : Good S h) (ep : p ∈ S) (eq : q ∈ S) (ea : a ∈ S)
    (np : p ≠ a) (nq : q ≠ a) (ne : p ≠ q)
    (e : faces (relative h 1 a) p q s t ((relative h 1 a).value p (time h p q)))
    (x : dist X (seen h S p s) ≤ d) (y : dist X (seen h S q t) ≤ d)
    (f : bounds (time h p a) u (time h q a)) (r : bounds (rate h a p) b (rate h a q)) :
    ∃ z, dist X ((test (relative h 1 a) u b).act S z) ≤ 3*d := by
  let F := relative h 1 a
  have k : F.value p (time h p q) = F.value q (time h p q) := by
    simp only [F,relative_value,tie g ep eq ne]
  have j := step_time g eq ea nq (time h p q)
  rw [←k] at j
  have l := ordered_face ((step_time g ep ea np (time h p q)).symm.trans j)
    e.1 e.2 f r
  rw [← step_time g ep ea np s,← step_time g eq ea nq t] at l
  rw [← along_paint h a] at x y
  exact test_near F x y l

end
end OrchardRoots.Glass

#print axioms OrchardRoots.Glass.rate_inj
#print axioms OrchardRoots.Glass.step_time
#print axioms OrchardRoots.Glass.ordered_face
#print axioms OrchardRoots.Glass.face_near
