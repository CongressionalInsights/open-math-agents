import Infinitesimal

/-!
# Differentiating prescribed independent coordinates
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem assign [CharZero K] {ι : Type*} {x : ι → L} (h : AlgebraicIndependent K x) (v : ι → L) :
    ∃ H : Derivation K L L, ∀ i, H (x i) = v i := by
  obtain ⟨g,hg,c,e⟩ := Motion.free_motion h v
  let f : L →ₗ[K] L :=
    { toFun := fun a => (g a).snd
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by
        intro a b
        rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,map_mul,
          TrivSqZeroExt.snd_mul,hg,c,smul_zero,add_zero,smul_eq_mul] }
  have prod (a b : L) : f (a*b) = a • f b + b • f a := by
    change (g (a*b)).snd = _
    rw [map_mul,TrivSqZeroExt.snd_mul,hg,hg,op_smul_eq_smul]
    rfl
  exact ⟨Derivation.mk' f prod,e⟩

def Fixed (K : Type*) [Field K] [Algebra K L] (x : L) :=
  ∀ H : Derivation K L L, H x = 0

theorem algebraic_of_fixed [CharZero K] {x : L} (h : Fixed K x) : IsAlgebraic K x := by
  by_contra n
  have hv : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr n
  obtain ⟨H,e⟩ := assign hv (fun _ => 1)
  exact zero_ne_one ((h H).symm.trans (e ()))

/-- The vertical line-parameter derivative. -/
structure Vertical (u v : L) (E : Derivation K L L) : Prop where
  eu : E u = 0
  ev : E v = 1

variable {u v x y : L} {E : Derivation K L L}

/-- Infinitesimal transport between two coefficients. -/
def Link (u v : L) (E : Derivation K L L) (x y : L) :=
  ∀ H : Derivation K L L, H y = H u * E x + H v * E y

lemma Link.shift (p : Vertical u v E) (h : Link u v E x y) :
    Link u v E (E x) (E y) := by
  intro H
  have e := h ⁅H,E⁆
  simp only [commutator_apply,p.eu,p.ev,map_zero,Derivation.map_one_eq_zero,zero_sub] at e
  rw [h H,map_add,leibniz,leibniz] at e
  simp only [smul_eq_mul] at e
  linear_combination e


lemma Link.stop (p : Vertical u v E) (du : ∃ H : Derivation K L L, H u = 1)
    (h : Link u v E x y) (ey : E y = 0) : E (E x) = 0 := by
  obtain ⟨H,hu⟩ := du
  have e := h.shift p H
  rw [ey,map_zero,map_zero,mul_zero,add_zero,hu,one_mul] at e
  exact e.symm

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.algebraic_of_fixed
