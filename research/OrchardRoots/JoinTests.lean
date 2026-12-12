import MovingJoins

/-!
# Only boundedly many independent families of first-order concurrence tests
-/

namespace OrchardRoots.Motion
open Submodule
open scoped Classical
noncomputable section

variable {A B ι : Type}

/-- A family of functions in a common finite-dimensional space. -/
def limited (F : A → B → D) : Prop :=
  ∃ W : Submodule ℝ (B → D), W.FG ∧ ∀ a, F a ∈ W

lemma limited.const (F : B → D) : limited (fun _ : A => F) :=
  ⟨_,fg_span_singleton _, fun _ => mem_span_singleton_self F⟩

lemma limited.sel [Finite ι] (p : B → ι) (u : A → ι → ℝ) :
    limited fun a b => TrivSqZeroExt.inl (R := ℝ) (M := ℝ) (u a (p b)) := by
  let h := (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).toLinearMap
  let f : (ι → ℝ) →ₗ[ℝ] (B → D) :=
    { toFun := fun v b => h (v (p b))
      map_add' := by intro x y; funext b; exact h.map_add _ _
      map_smul' := by intro c x; funext b; exact h.map_smul _ _ }
  exact ⟨_,fg_range f, fun a => ⟨u a,rfl⟩⟩

lemma limited.add {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b + G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.sup hv, fun a => add_mem_sup (fu a) (gv a)⟩

lemma limited.sub {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b - G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.sup hv, fun a => (U ⊔ V).sub_mem (mem_sup_left (fu a)) (mem_sup_right (gv a))⟩

lemma limited.mul {F G : A → B → D} (f : limited F) (g : limited G) :
    limited (fun a b => F a b * G a b) := by
  obtain ⟨U,hu,fu⟩ := f
  obtain ⟨V,hv,gv⟩ := g
  exact ⟨_,hu.mul hv, fun a => mul_mem_mul (fu a) (gv a)⟩

def two (F : A → B → Pt D) : Prop :=
  (limited fun a b => (F a b).1) ∧ limited fun a b => (F a b).2

lemma two.const (F : B → Pt D) : two (fun _ : A => F) :=
  ⟨limited.const _,limited.const _⟩

lemma two.fixed [Finite ι] (p : B → ι) :
    two (fun z : ι → P => fun b => moving z 0 (p b)) :=
  ⟨limited.sel p (fun z : ι → P => fun i => (z i).1),
    limited.sel p (fun z : ι → P => fun i => (z i).2)⟩

lemma two.sub {F G : A → B → Pt D} (f : two F) (g : two G) :
    two fun a b => F a b - G a b :=
  ⟨f.1.sub g.1, f.2.sub g.2⟩

lemma two.det {F G : A → B → Pt D} (f : two F) (g : two G) :
    limited fun a b => wedge (F a b) (G a b) :=
  (f.1.mul g.2).sub (f.2.mul g.1)

abbrev Probe (ι : Type) := (ι → Pt D) × ι × ι × ι

def tests (z : ι → P) (a : Probe ι) : D :=
  trio a.1 (moving z 0) a.2.1 a.2.2.1 a.2.2.2

theorem limited_tests (ι : Type) [Finite ι] : limited (tests (ι := ι)) := by
  have one (i j h : Probe ι → ι) :
      limited fun z : ι → P => fun a : Probe ι =>
        wedge (a.1 (i a)) (moving z 0 (i a)) *
          wedge (a.1 (j a) - moving z 0 (j a)) (a.1 (h a) - moving z 0 (h a)) :=
    ((two.const _).det (two.fixed i)).mul
      (((two.const _).sub (two.fixed j)).det ((two.const _).sub (two.fixed h)))
  exact ((one (·.2.1) (·.2.2.1) (·.2.2.2)).add
    (one (·.2.2.1) (·.2.2.2) (·.2.1))).add (one (·.2.2.2) (·.2.1) (·.2.2.1))

lemma test_span {T : Set (ι → P)} {x z u : ι → P}
    (hz : tests z ∈ span ℝ (tests '' T)) (h : ∀ w ∈ T, admissible x w u) :
    admissible x z u := by
  intro i j k
  let a : Probe ι := (moving x u,i,j,k)
  change tests z a = 0
  generalize tests z = v at hz ⊢
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v,hv,rfl⟩ := hw
    exact h v hv i j k
  | zero => rfl
  | add b c _ _ b0 c0 => simp [b0,c0]
  | smul r b _ b0 => simp [b0]

end
end OrchardRoots.Motion
