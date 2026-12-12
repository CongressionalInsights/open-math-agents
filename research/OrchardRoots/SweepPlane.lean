import SweepBoxes
import FormalConjectures.GreensOpenProblems.«69»

/-!
# A uniform partition of marked straight lines at every scale
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section


abbrev Pt := ℝ × ℝ

def coord (h : ℝ) (p : Pt) := p.1 + h*p.2

def val (h t : ℝ) (p : Pt) := p.2 + t*coord h p

variable {A : Finset Pt} {m k : ℕ}

lemma shear (A : Finset Pt) : ∃ h, Set.InjOn (coord h) (↑A) := by
  let bad (x : Pt × Pt) := (x.2.1-x.1.1)/(x.1.2-x.2.2)
  obtain ⟨h,nh⟩ := Infinite.exists_notMem_finset ((A ×ˢ A).image bad)
  refine ⟨h,?_⟩
  intro p hp q hq eq
  unfold coord at eq
  by_cases b : p.2 = q.2
  · rw [b] at eq
    exact Prod.ext (add_right_cancel eq) b
  exfalso
  apply nh
  refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr b)).mpr (by linarith)

lemma fiber_cap (cap : Green69.AtMostOnLine k A) (h : ℝ) (t : ℕ → ℝ) :
    Limited A (fun i => val h (t i)) k := by
  intro i z
  apply cap _ (filter_subset ..)
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    ⟨(-h*z,z),(1+h*t i,-t i),?_⟩
  intro p hp
  have e := (mem_filter.mp hp).2
  refine ⟨coord h p,?_⟩
  rw [vadd_eq_add,← e]
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,val,coord]
    <;> ring

lemma on_join {h : ℝ} (inj : Set.InjOn (coord h) (↑A)) {p q : Pt}
    (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) :
    ∃ t, ∀ x ∈ line[ℝ,p,q], val h t x = val h t p := by
  have c : coord h q - coord h p ≠ 0 :=
    sub_ne_zero.mpr fun e => ne (inj hp hq e.symm)
  let t := (p.2-q.2)/(coord h q-coord h p)
  have d : t*(coord h q-coord h p) = p.2-q.2 := div_mul_cancel₀ _ c
  refine ⟨t,?_⟩
  intro x hx
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,val,coord,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  unfold coord at d
  linear_combination s*d

lemma timeline (T : Finset ℝ) :
    ∃ t : ℕ → ℝ, Monotone t ∧ ∀ x ∈ T, ∃ i ≤ T.card, t i = x := by
  by_cases e : T.card = 0
  · exact ⟨fun _ => 0,monotone_const,by simp [card_eq_zero.mp e]⟩
  let b := T.orderIsoOfFin rfl
  let idx (n : ℕ) : Fin T.card := ⟨min n (T.card-1),by omega⟩
  refine ⟨fun i => (b (idx i)).val,?_,?_⟩
  · intro i j l
    exact b.monotone (show idx i ≤ idx j from min_le_min_right _ l)
  intro x hx
  obtain ⟨i,hi⟩ := b.surjective ⟨x,hx⟩
  have g : idx i.val = i := by
    apply Fin.ext
    simp only [idx]
    omega
  exact ⟨i.val,i.isLt.le,by dsimp only; rw [g,hi]⟩

/-- Every original event is assigned exactly once and keeps every one of its points. -/
theorem plane {I : Type} {S : Finset I} {H : I → Finset Pt} (cap : Green69.AtMostOnLine k A)
    (mp : 0 < m) (ma : m ≤ A.card)
    (g : ∀ a ∈ S, H a ⊆ A ∧ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ z ∈ H a, z ∈ line[ℝ,p,q]) :
    Nonempty (Cover A S H k m) := by
  obtain ⟨h,inj⟩ := shear A
  have chooseTime (a : I) (ha : a ∈ S) : ∃ t p, ∀ z ∈ H a, val h t z = val h t p := by
    obtain ⟨_,p,hp,q,hq,l,r⟩ := g a ha
    obtain ⟨t,w⟩ := on_join inj hp hq l
    exact ⟨t,p,fun z hz => w z (r z hz)⟩
  choose! v p straight using chooseTime
  obtain ⟨t,inc,all⟩ := timeline (S.image v)
  apply together (n := (S.image v).card) (fiber_cap cap h t)
    (linear_once Prod.snd (coord h) inc) mp ma
  intro a ha
  obtain ⟨i,l,e⟩ := all _ (mem_image_of_mem v ha)
  refine ⟨(g a ha).1,i,l,p a,?_⟩
  rw [e]
  exact straight a ha

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.plane
