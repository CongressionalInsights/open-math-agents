import DenseRatio
import Spatial
import LocalConic

/-!
# Two motions of the endpoints with every middle point fixed
-/

namespace OrchardRoots.Fixed
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {A : Finset P} {E U : Finset (P × P)} {k n C R H : ℕ}
  {x z a : P} {s : P → P → ℝ} {u v g h : P → P}

/-- The coefficient s is the one satisfying s(x-y)=z-y.
Off the graph choose arbitrary nonzero values. -/
structure Chords (A : Finset P) (E : Finset (P × P)) (s : P → P → ℝ) : Prop where
  nz : ∀ x z, s x z ≠ 0
  left : ∀ e ∈ E, e.1 ∈ A
  right : ∀ e ∈ E, e.2 ∈ A
  distinct : ∀ x z, (x,z) ∈ E → x ≠ z
  marked : ∀ x z, (x,z) ∈ E → ∃ y ∈ A, s x z • (x-y) = z-y

lemma Chords.sub (d : Chords A E s) (sub : U ⊆ E) : Chords A U s :=
  ⟨d.nz,fun _ e => d.left _ (sub e),fun _ e => d.right _ (sub e),
    fun x z e => d.distinct x z (sub e),fun x z e => d.marked x z (sub e)⟩

lemma flipped (d : (x,z) ∈ E.image Prod.swap) : (z,x) ∈ E := by
  obtain ⟨e,h,f⟩ := mem_image.mp d
  have g := congrArg Prod.swap f
  rw [Prod.swap_swap] at g
  change e = (z,x) at g
  rwa [←g]

def backwards (s : P → P → ℝ) (x z : P) := (s z x)⁻¹

lemma Chords.swap (d : Chords A E s) : Chords A (E.image Prod.swap) (backwards s) := by
  refine ⟨fun x z => inv_ne_zero (d.nz z x),?_,?_,?_,?_⟩
  · intro p h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact d.right e he
  · intro p h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact d.left e he
  · intro x z h
    have hz : (z,x) ∈ E := flipped h
    exact (d.distinct z x hz).symm
  intro x z h
  have hz : (z,x) ∈ E := flipped h
  obtain ⟨y,hy,e⟩ := d.marked z x hz
  exact ⟨y,hy,by rw [backwards,←e,inv_smul_smul₀ (d.nz z x)]⟩

def Hold (s : P → P → ℝ) (u g : P → P) (x z : P) :=
  s x z * wedge (x-z) (u x) = wedge (x-z) (g z)

def Two (E : Finset (P × P)) (s : P → P → ℝ) (u v g h : P → P) :=
  ∀ x z, (x,z) ∈ E → Hold s u g x z ∧ Hold s v h x z

def Full (E : Finset (P × P)) (u v : P → P) :=
  ∀ e ∈ E, wedge (u e.1) (v e.1) ≠ 0

lemma Hold.swap (p : Hold s u g x z) (n : s x z ≠ 0) :
    Hold (backwards s) g u z x := by
  unfold Hold at *
  rw [backwards,←neg_sub x z]
  simp only [wedge,Prod.fst_neg,Prod.snd_neg] at *
  field_simp
  linear_combination p

lemma Two.swap (b : Two E s u v g h) (d : Chords A E s) :
    Two (E.image Prod.swap) (backwards s) g h u v := by
  intro x z p
  have hz : (z,x) ∈ E := flipped p
  exact ⟨(b z x hz).1.swap (d.nz _ _),(b z x hz).2.swap (d.nz _ _)⟩

lemma Two.sub (b : Two E s u v g h) (ss : U ⊆ E) : Two U s u v g h :=
  fun x z e => b x z (ss e)

lemma Full.sub (a : Full E u v) (ss : U ⊆ E) : Full U u v :=
  fun _ e => a _ (ss e)

lemma hold_iff {y : P} (nz : x ≠ z) (eq : s x z • (x-y) = z-y) :
    Hold s u g x z ↔ wedge (u x) (z-y) + wedge (x-y) (g z) = 0 := by
  have sn : 1-s x z ≠ 0 := fun e => nz (sub_left_inj.mp
    (show x-y = z-y by rw [←eq,←sub_eq_zero.mp e,one_smul]))
  have a : x-z = (1-s x z) • (x-y) := by rw [sub_smul,one_smul,eq];abel
  rw [Hold,a,wedge_smul,wedge_smul,←eq,wedge_smul',wedge_swap (u x)]
  exact ⟨fun e => mul_left_cancel₀ sn (by linear_combination -e),
    fun e => by linear_combination (s x z-1)*e⟩

end
end OrchardRoots.Fixed

#print axioms OrchardRoots.Fixed.hold_iff
#print axioms OrchardRoots.Fixed.Two.swap
