import TwoFrames

/-!
# Repeated ratios or a sextic on common neighbors of a fixed frame
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}
variable {ι : Type} {X : ι → P} {i j : ι}

variable {Y : Finset P}

lemma swapped (d : Chords A E s) (o : Two E s u v g h)
    (p : ∀ i, (X i,z) ∈ E) (i j a b : ι) :
    value (box X (u ∘ X) (v ∘ X) i j a b) z =
      value (box X (u ∘ X) (v ∘ X) i b a j) z := by
  let W := fun i => s (X i) z
  have eq (i j a b : ι) : (W i*W j)*(W a*W b)*value (box X (u ∘ X) (v ∘ X) i j a b) z =
      (wedge (g z) (h z)*value (sec X i j) z) *
      (wedge (g z) (h z)*value (sec X a b) z) * value (sec X i b) z * value (sec X a j) z := by
    rw [←bracket o (p i) (p j),←bracket o (p a) (p b)]
    simp only [W,Motion.box,Q,value,map_mul]
    ring
  have t : W i*W j*(W a*W b) ≠ 0 := mul_ne_zero
    (mul_ne_zero (d.nz _ _) (d.nz _ _)) (mul_ne_zero (d.nz _ _) (d.nz _ _))
  apply mul_left_cancel₀ t
  rw [eq,show W i*W j*(W a*W b) = W i*W b*(W a*W j) by ring,eq]
  ring

lemma compare_at (d : Chords A E s) (o : Two E s u v g h)
    (p : ∀ i, (X i,z) ∈ E) (i j l : ι) {t : ℝ}
    (e : Q u v X i j * sec X i l = MvPolynomial.C t * (Q u v X i l * sec X i j))
    (nz : value (Q u v X i l * sec X i j) z ≠ 0) : s (X l) z = t*s (X j) z := by
  have a : s (X i) z * (s (X j) z * value (Q u v X i j * sec X i l) z) =
      s (X i) z * (s (X l) z * value (Q u v X i l * sec X i j) z) := by
    have f := bracket o (p i) (p j)
    have r := bracket o (p i) (p l)
    simp only [value,map_mul] at f r ⊢
    linear_combination eval (atPt z) (sec X i l) * f - eval (atPt z) (sec X i j) * r
  have w := mul_left_cancel₀ (d.nz _ _) a
  apply mul_right_cancel₀ nz
  rw [←w,e]
  unfold value
  rw [map_mul,eval_C]
  ring

theorem ratios_or_curve (d : Chords A E s) (o : Two E s u v g h) (f : Full E u v)
    (yn : Y.Nonempty) (ne : Function.Injective X) (room : Room X)
    (adj : ∀ i, ∀ z ∈ Y, (X i,z) ∈ E) :
    ∃ G : Curve, G ≠ 0 ∧ G.totalDegree ≤ 6 ∧
      ((∀ z ∈ Y, value G z = 0) ∨ ∃ i j, i ≠ j ∧ ∃ t : ℝ, t ≠ 0 ∧
        ∀ z ∈ Y, value G z ≠ 0 → s (X i) z = t * s (X j) z) := by
  by_cases det : determines Y id
  · obtain ⟨z,hz⟩ := yn
    have strong (i) : wedge (u (X i)) (v (X i)) ≠ 0 := f _ (adj i z hz)
    have pat : Pattern X (u ∘ X) (v ∘ X) := by
      refine ⟨ne,fun i j ij => Q_ne (strong i) (strong j) (ne.ne ij),?_⟩
      intro i j a b
      apply sub_eq_zero.mp
      refine det _ ((totalDegree_sub ..).trans (max_le (box_degree ..) (box_degree ..))) ?_
      intro y hy
      have w := swapped d o (fun i => adj i y hy) i j a b
      unfold value at w ⊢
      rw [map_sub,sub_eq_zero]
      exact w
    obtain ⟨i,j,l,ij,il,jl,t,tn,eq⟩ := pat.constant_ratio room
    refine ⟨Q u v X i l * sec X i j,mul_ne_zero (pat.nz i l il) (edge_prime (ne.ne ij)).ne_zero,
      ?_,Or.inr ⟨l,j,jl.symm,t,tn,fun y hy => compare_at d o (fun i => adj i y hy) i j l eq⟩⟩
    have a : (sec X i j).totalDegree = 1 := edge_degree (ne.ne ij)
    exact (totalDegree_mul ..).trans ((Nat.add_le_add (quad_degree ..) a.le).trans (by decide))
  unfold determines at det
  push Not at det
  obtain ⟨G,gd,e,nz⟩ := det
  exact ⟨G,nz,gd,Or.inl e⟩

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.ratios_or_curve
