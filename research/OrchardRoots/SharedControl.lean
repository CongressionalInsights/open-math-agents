import LocalControl

/-!
# Simultaneous algebraic detection on the union of locally controlled sets
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

variable {t : Fin 4 → ℝ²} {i : Fin 4}

variable {J I : Type} {R : ℝ² → Finset ℝ²}

lemma escape (d : AllRules D M) (bm : B.card ≤ M) (a : Fin r → ℝ)
    (R : ℝ² → Finset ℝ²) (size : ∀ x, (R x).card ≤ 6) :
    ∃ g, Faithful B g ∧ Static B a g ∧
      ∀ x ∈ B, g x ∈ R x ∨ g x = x → g x = x ∧ contains D a (chart x) := by
  obtain ⟨W,h⟩ := pack R size B
  obtain ⟨z,sh,lock,avoid⟩ := d (↥B) (by rwa [Fintype.card_coe]) (points B) a W
  refine ⟨relabel z,faithful_of_shape sh,?_,?_⟩
  · intro i force
    have e (b) : z i b = view (points B) i b := by
      apply lock
      intro v k f
      rw [force v k f]
      fin_cases b <;> rfl
    apply chart.injective
    rw [relabel_at z i,e 0,e 1]
    rfl
  intro t ht m
  let i : B := ⟨t,ht⟩
  have good (b : Fin 2) : z i b = view (points B) i b ∧ listed D a (view (points B) i b) := by
    refine (avoid i b).resolve_right ?_
    rintro ⟨ne,out⟩
    have val : z i b = atPt (chart (relabel z t)) b := by
      rw [relabel_at z i]
      fin_cases b <;> rfl
    rcases m with mem|eq
    · obtain ⟨j,e⟩ := h i _ mem
      exact out j (val.trans (e b).symm)
    rw [eq] at val
    exact ne val
  refine ⟨chart.injective ?_,fun b => (good b).2⟩
  rw [relabel_at z i,(good 0).1,(good 1).1]
  rfl

lemma shared_control {α : Type} {F : α → Finset ℝ²}
    {b : α → Fin h → ℝ}
    (sub : ∀ i, F i ⊆ B) (cover : ∀ p ∈ A, ∃ i, p ∈ F i)
    (ctl : ∀ i, ∃ R, Control (F i) (b i) R)
    (inc : ∀ i j, ∃ k, a k = b i j) :
    ∃ R : ℝ² → Finset ℝ², (∀ x, (R x).card ≤ 6) ∧
      ∀ g, Faithful B g → Static B a g → ∀ p ∈ A, g p ∈ R p := by
  have each (x) : ∃ D : Finset ℝ², D.card ≤ 6 ∧
      ∀ g, Faithful B g → Static B a g → x ∈ A → g x ∈ D := by
    by_cases h : x ∈ A
    · obtain ⟨i,xi⟩ := cover x h
      obtain ⟨R,size,forced⟩ := ctl i
      exact ⟨R x,size x,fun g f s _ =>
        forced g (Faithful_small (sub i) f) (s.small (sub i) (inc i)) _ xi⟩
    exact ⟨∅,by simp,fun _ _ _ u => (h u).elim⟩
  choose R size all using each
  exact ⟨R,size,fun g f st p => all p g f st⟩

/-- All controlled labels must stay fixed in the same escaping placement.
Two original carrier lines then retain their intersection as well. -/
lemma list_joint (d : AllRules D M) (size : B.card ≤ M)
    (s : A ⊆ B) (pt : p ∈ B) (tb : ∀ i, t i ∈ A)
    (sub : ∀ l ∈ T, l ∈ four S) (j : Joint T t p) (a : Fin r → ℝ)
    (ctl : ∃ R : ℝ² → Finset ℝ², (∀ x, (R x).card ≤ 6) ∧
      ∀ g, Faithful B g → Static B a g → ∀ p ∈ A, g p ∈ R p) :
    contains D a (chart p) ∧ ∀ x ∈ A, contains D a (chart x) := by
  obtain ⟨R,n,all⟩ := ctl
  obtain ⟨g,f,h,good⟩ := escape d size a R n
  have e (x) (hx : x ∈ A) := good x (s hx) (Or.inl (all g f h x hx))
  have fix := j.fixed sub f pt (fun i => s (tb i)) (fun i => (e _ (tb i)).1)
  exact ⟨(good p pt (Or.inr fix)).2,fun x hx => (e _ hx).2⟩

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.shared_control
#print axioms OrchardRoots.Recover.list_joint
