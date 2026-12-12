import TrackFrame

/-!
# The base points or the forced span locus lie on one bounded-degree curve
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}

def complexity (M : ℕ) := loss (M*2) 2

theorem Scan.alternative (f : Scan B) (g : B → ℝ)
    (m : H.card ≤ n) (frame : Frame s x z H)
    (live : ∀ j ∈ s, ∃ v : B, f.query (x j).base v = x j ∧ g v ≠ 0) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ complexity n ∧
      ((∀ j ∈ s, value F (x j).base = 0) ∨ (∀ p, f.inc H p g → value F p = 0)) := by
  have size : (H ×ˢ (univ : Finset (Fin 2))).card ≤ n*2 := by
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ m
  obtain ⟨F,nz,d,h⟩ := rank_locus _ size f.fn (fun t => C (g t))
    (fun i _ => f.degree i) (by simp)
  refine ⟨F,nz,d,?_⟩
  have e (p : P) : readFn (fun t => C (g t)) p = g := by ext; simp [readFn,value]
  unfold testAt at h
  simp only [e] at h
  by_cases all : ∀ j ∈ s, value F (x j).base = 0
  · exact Or.inl all
  push Not at all
  obtain ⟨j,hj,off⟩ := all
  obtain ⟨u,eq,ne⟩ := live _ hj
  right
  intro p hg
  by_contra bad
  have t := (h p (x j).base bad off).mp hg
  refine ne (t.at_zero u ?_)
  intro r hr
  rw [f.read,eq,frame.zero j hj _ (mem_product.mp hr).1,mul_zero]

lemma inject_scale {f : Scan B} {h : B → ℝ} {a : ℝ} (nz : a ≠ 0)
    (e : f.inc H p (fun t => a * h t)) : f.inc H p h := by
  have u := belongs.smul e a⁻¹
  change belongs _ _ (a⁻¹ • a • h) at u
  rwa [inv_smul_smul₀ nz] at u

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.Scan.alternative
