import Mathlib

/-!
# Four concurrent cells in homogeneous coordinates

The section 6 calculation. A lift of the two rows has fixed displacement D,
and a lift of the two columns has fixed displacement E. The output scale is
unique given only the output lifts and the fixed vector E.
-/

namespace OrchardRoots
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Independence of the three homogeneous representatives, in coefficients. -/
def Indep3 (p q d : V) : Prop :=
  ∀ a b c : ℝ, a • p + b • q + c • d = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- Collinearity of a nonzero representative with two given points. -/
def Join (x p q : V) : Prop := ∃ a b : ℝ, x = a • p + b • q

theorem crossing {p r d x : V} (hi : Indep3 p r d) (hx : x ≠ 0)
    (h₀ : Join x p r) (h₁ : Join x (p+d) (r+d)) :
    ∃ s : ℝ, s ≠ 0 ∧ p-r = s • x := by
  obtain ⟨a,b,e⟩ := h₀
  obtain ⟨u,v,f⟩ := h₁
  have rel : (u-a) • p + (v-b) • r + (u+v) • d = 0 := by
    linear_combination (norm := module) e - f
  obtain ⟨_,_,h⟩ := hi _ _ _ rel
  have hv : v = -u := by linarith
  have eq : x = u • (p-r) := by rw [f,hv]; module
  have hu : u ≠ 0 := by
    intro z
    apply hx
    rw [eq,z,zero_smul]
  exact ⟨u⁻¹, inv_ne_zero hu, by rw [eq, inv_smul_smul₀ hu]⟩

/-- No input label is needed to distinguish two possible scales of the output. -/
theorem scale_unique {R R' E : V} (hE : E ≠ 0)
    {s t : ℝ} (hs : R' = R - s • E) (ht : R' = R - t • E) : s = t := by
  have he := sub_right_inj.mp (hs.symm.trans ht)
  have z : (s-t) • E = 0 := by rw [sub_smul, he, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right hE)

/-- One base of a rectangle. Each column supplies two actual incidences.
The scale is nonzero and is determined by R, R' and E alone. -/
theorem four_cells {P Q R R' D E : V}
    (h₀ : Indep3 P R D) (h₁ : Indep3 P R' D) (h₂ : Indep3 Q R E)
    (hq : Q ≠ 0) (hq' : Q+E ≠ 0) (he : E ≠ 0)
    (a : Join Q P R) (b : Join Q (P+D) (R+D))
    (c : Join (Q+E) P R') (d : Join (Q+E) (P+D) (R'+D))
    (out : Join R' R E) :
    ∃ s : ℝ, s ≠ 0 ∧ R' = R - s • E ∧ P = R + s • Q ∧
      ∀ t : ℝ, R' = R - t • E → t = s := by
  obtain ⟨s,ns,hs⟩ := crossing h₀ hq a b
  obtain ⟨t,_,ht⟩ := crossing h₁ hq' c d
  obtain ⟨u,v,hv⟩ := out
  have rel : (s-t) • Q + (1-u) • R + (-t-v) • E = 0 := by
    linear_combination (norm := module) ht - hs + hv
  obtain ⟨hst,hu,hvt⟩ := h₂ _ _ _ rel
  have r : R' = R - s • E := by
    rw [hv, show u = 1 by linarith, show v = -s by linarith]
    module
  exact ⟨s,ns,r,by linear_combination (norm := module) hs,fun _ h => scale_unique he h r⟩


open Matrix in
/-- The specialization (2). The first join is the prescribed line, the
second starts on that line and ends off it. Polynomial concurrence forces
the third pair to line up with the second starting point, even for a
collapsed third pair. Works also over algebraically closed fields. -/
theorem specialize_join {K : Type*} [Field K]
    (a b h p q r : Fin 3 → K)
    (on_line : b ⬝ᵥ (a ⨯₃ p) = 0)
    (outside : (a ⨯₃ p) ⬝ᵥ q ≠ 0)
    (concurrence : ((a ⨯₃ p) ⨯₃ (b ⨯₃ q)) ⬝ᵥ (h ⨯₃ r) = 0) :
    b ⬝ᵥ (h ⨯₃ r) = 0 := by
  rw [cross_cross_eq_smul_sub_smul', on_line, zero_smul, sub_zero,
    smul_dotProduct, smul_eq_mul] at concurrence
  exact (mul_eq_zero.mp concurrence).resolve_left outside

/-- On ANY index set of retained bases the scale can be chosen on the
output label alone. There is no thinning or replacement of a base. -/
theorem same_labels {I A B C : Type*} (row : I → A) (col : I → B) (out : I → C)
    (P : A → V) (Q : B → V) (R R' : C → V) (D E : V) (he : E ≠ 0)
    (geometry : ∀ i : I,
      let p := P (row i)
      let q := Q (col i)
      let r := R (out i)
      let t := R' (out i)
      Indep3 p r D ∧ Indep3 p t D ∧ Indep3 q r E ∧ q ≠ 0 ∧ q+E ≠ 0 ∧
      Join q p r ∧ Join q (p+D) (r+D) ∧ Join (q+E) p t ∧
      Join (q+E) (p+D) (t+D) ∧ Join t r E) :
    ∃ s : C → ℝ, (∀ c, s c ≠ 0) ∧
      ∀ i, P (row i) = R (out i) + s (out i) • Q (col i) := by
  classical
  have raw : ∀ i, ∃ s : ℝ, s ≠ 0 ∧ R' (out i) = R (out i) - s • E ∧
      P (row i) = R (out i) + s • Q (col i) := by
    intro i
    obtain ⟨h₀,h₁,h₂,hq,hq',a,b,c,d,h⟩ := geometry i
    obtain ⟨s,ns,eq,f,_⟩ := four_cells h₀ h₁ h₂ hq hq' he a b c d h
    exact ⟨s,ns,eq,f⟩
  have well : ∀ c, ∃ s : ℝ, s ≠ 0 ∧ ∀ i, out i = c →
      P (row i) = R c + s • Q (col i) := by
    intro c
    by_cases hc : ∃ j, out j = c
    · obtain ⟨j,rfl⟩ := hc
      obtain ⟨s,ns,r,_⟩ := raw j
      refine ⟨s,ns,?_⟩
      intro i eq
      obtain ⟨t,_,r',f⟩ := raw i
      rw [eq] at r' f
      rwa [scale_unique he r' r] at f
    · exact ⟨1, one_ne_zero, fun i h => (hc ⟨i,h⟩).elim⟩
  choose s ns h using well
  exact ⟨s,ns,fun i => h (out i) i rfl⟩

#print axioms specialize_join
#print axioms same_labels
#print axioms crossing
#print axioms four_cells
end OrchardRoots
