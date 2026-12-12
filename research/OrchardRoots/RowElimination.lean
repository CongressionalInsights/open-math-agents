import FactorPattern

/-!
# Eliminating one generator in a family of functions
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {x y : P} {d n : ℕ}

def belongs (s : Finset I) (f : I → B → ℝ) (g : B → ℝ) :=
  g ∈ Submodule.span ℝ (f '' (s : Set I))

lemma belongs.mem {i : I} {f : I → B → ℝ} (hi : i ∈ s) : belongs s f (f i) :=
  Submodule.subset_span ⟨i,hi,rfl⟩

lemma belongs.sub {f : I → B → ℝ} {g h : B → ℝ}
    (u : belongs s f g) (v : belongs s f h) : belongs s f (g-h) :=
  Submodule.sub_mem _ u v

lemma belongs.add {f : I → B → ℝ} {g h : B → ℝ}
    (u : belongs s f g) (v : belongs s f h) : belongs s f (g+h) :=
  Submodule.add_mem _ u v

lemma belongs.smul {f : I → B → ℝ} {g : B → ℝ}
    (u : belongs s f g) (r : ℝ) : belongs s f (r • g) :=
  Submodule.smul_mem _ _ u

lemma belongs.mono {f : I → B → ℝ} {g : B → ℝ} {J : Type} {t : Finset J} {p : J → B → ℝ}
    (u : belongs s f g) (e : ∀ i ∈ s, belongs t p (f i)) : belongs t p g := by
  apply Submodule.span_le.mpr _ u
  rintro _ ⟨i,hi,rfl⟩
  exact e i hi

lemma belongs.at_zero {f : I → B → ℝ} {g : B → ℝ}
    (u : belongs s f g) (b : B) (v : ∀ i ∈ s, f i b = 0) : g b = 0 := by
  unfold belongs at u
  induction u using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact v i hi
  | zero => rfl
  | add _ _ _ _ e h => simp [e,h]
  | smul _ _ _ e => simp [e]

def cut (a : B → ℝ) (b : B) (v : B → ℝ) :=
  a b • v - v b • a

lemma row_cut {i : I} (f : I → B → ℝ) (g : B → ℝ) (b : B)
    (hi : i ∈ s) (nz : f i b ≠ 0) :
    belongs s f g ↔ belongs (s.erase i) (fun j => cut (f i) b (f j)) (cut (f i) b g) := by
  refine ⟨fun r => ?_,fun r => ?_⟩
  · unfold belongs at r
    induction r using Submodule.span_induction with
    | mem q h =>
      obtain ⟨j,hj,rfl⟩ := h
      by_cases e : j = i
      · subst j
        unfold cut
        rw [sub_self]
        exact Submodule.zero_mem _
      exact belongs.mem (f := fun j => cut (f i) b (f j)) (mem_erase.mpr ⟨e,hj⟩)
    | zero =>
      have d : cut (f i) b 0 = 0 := by simp [cut]
      rw [d]
      exact Submodule.zero_mem _
    | add q w _ _ r t =>
      rw [show cut (f i) b (q+w) = cut (f i) b q + cut (f i) b w by
        ext; simp [cut];ring]
      exact r.add t
    | smul c q _ r =>
      rw [show cut (f i) b (c • q) = c • cut (f i) b q by ext; simp [cut];ring]
      exact r.smul _
  have v : belongs s f (f i) := belongs.mem hi
  have a : belongs s f (cut (f i) b g) :=
    r.mono (fun j hj =>
      ((belongs.mem (f := f) (mem_erase.mp hj).2).smul _).sub (v.smul _))
  have e := (a.add (v.smul (g b))).smul (f i b)⁻¹
  rwa [cut,sub_add_cancel,inv_smul_smul₀ nz] at e

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.row_cut
