import Products
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Module

/-!
# Homotheties as parameter points

Write a homothety as the pair of its multiplier and translation vector.
Right multiplication is affine in these parameters. This lets us bound
collinear subsets of a product set by counting representations.
-/
namespace OrchardRoots
open Finset Products
open scoped Pointwise Classical

/-- Every subset on a parametric affine line has size at most k.
A constant parametrization is allowed. -/
def Capped {V : Type*} [AddCommGroup V] [Module ℝ V] (S : Finset V) (k : ℕ) : Prop :=
  ∀ T ⊆ S, ∀ p v : V, (∀ x ∈ T, ∃ t : ℝ, x = p + t • v) → T.card ≤ k

@[ext] structure Homot (V : Type*) where
  scale : ℝ
  offset : V
  nz : scale ≠ 0

namespace Homot
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section

instance : One (Homot V) where
  one := ⟨1,0,one_ne_zero⟩
instance : Mul (Homot V) where
  mul g h := ⟨g.scale*h.scale,g.offset + g.scale • h.offset,mul_ne_zero g.nz h.nz⟩
instance : Inv (Homot V) where
  inv g := ⟨g.scale⁻¹,-(g.scale⁻¹ • g.offset),inv_ne_zero g.nz⟩
@[simp] lemma mul_scale (g h : Homot V) : (g*h).scale = g.scale*h.scale := rfl
@[simp] lemma mul_offset (g h : Homot V) :
    (g*h).offset = g.offset + g.scale • h.offset := rfl
@[simp] lemma inv_scale (g : Homot V) : g⁻¹.scale = g.scale⁻¹ := rfl
@[simp] lemma inv_offset (g : Homot V) : g⁻¹.offset = -(g.scale⁻¹ • g.offset) := rfl
omit [Module ℝ V] in
@[simp] lemma one_scale : (1 : Homot V).scale = 1 := rfl
omit [Module ℝ V] in
@[simp] lemma one_offset : (1 : Homot V).offset = 0 := rfl

instance : Group (Homot V) where
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  mul_assoc g h i := by ext <;> simp [mul_assoc,mul_smul,smul_add,add_assoc]
  inv_mul_cancel g := by ext <;> simp [g.nz]

def atPoint (g : Homot V) (x : V) := g.offset + g.scale • x

@[simp] lemma one_at (x : V) : (1 : Homot V).atPoint x = x := by simp [atPoint]
lemma mul_at (g h : Homot V) (x : V) : (g*h).atPoint x = g.atPoint (h.atPoint x) := by
  simp [atPoint,add_assoc,mul_smul,smul_add]

@[simp] lemma inv_at (g : Homot V) (x : V) : g⁻¹.atPoint (g.atPoint x) = x := by
  rw [← mul_at,inv_mul_cancel,one_at]
@[simp] lemma at_inv (g : Homot V) (x : V) : g.atPoint (g⁻¹.atPoint x) = x := by
  rw [← mul_at,mul_inv_cancel,one_at]

lemma at_injective (g : Homot V) : Function.Injective g.atPoint :=
  Function.LeftInverse.injective (g := g⁻¹.atPoint) (inv_at g)

lemma eq_of_two {g h : Homot V} {x y : V} (xy : x ≠ y)
    (hx : g.atPoint x = h.atPoint x) (hy : g.atPoint y = h.atPoint y) : g = h := by
  have e : (g.scale - h.scale) • (x-y) = 0 := by
    unfold atPoint at hx hy
    rw [sub_smul,smul_sub,smul_sub]
    apply sub_eq_zero.mpr
    have hh := congrArg₂ (fun a b : V => a - b) hx hy
    simpa only [add_sub_add_left_eq_sub] using hh
  have s := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr xy))
  unfold atPoint at hx
  rw [s] at hx
  exact Homot.ext s (add_right_cancel hx)

def trans (v : V) : Homot V := ⟨1,v,one_ne_zero⟩
omit [AddCommGroup V] [Module ℝ V] in
@[simp] lemma trans_offset (v : V) : (trans v).offset = v := rfl
omit [AddCommGroup V] [Module ℝ V] in
@[simp] lemma trans_scale (v : V) : (trans v).scale = 1 := rfl
omit [Module ℝ V] in
@[simp] lemma trans_zero : trans (0 : V) = 1 := rfl
@[simp] lemma trans_mul (v w : V) : trans v * trans w = trans (v+w) := by ext <;> simp
@[simp] lemma trans_inv (v : V) : (trans v)⁻¹ = trans (-v) := by ext <;> simp
lemma trans_pow (v : V) (n : ℕ) : (trans v)^n = trans ((n : ℝ) • v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,trans_mul,Nat.cast_succ,add_smul,one_smul]

lemma conjugate (g : Homot V) (v : V) : g * trans v * g⁻¹ = trans (g.scale • v) := by
  ext <;> simp [← mul_smul,g.nz,add_assoc]

/-- Collinearity in the affine space of parameters. -/
def OnLine (S : Finset (Homot V)) : Prop :=
  ∃ (a b : ℝ) (p v : V), ∀ g ∈ S, ∃ t : ℝ, g.scale = a+t*b ∧ g.offset = p+t • v

def Thin (S : Finset (Homot V)) (k : ℕ) : Prop :=
  ∀ T ⊆ S, OnLine T → T.card ≤ k

/-- Right multiplication preserves lines of parameters. -/
lemma onLine_right {T S : Finset (Homot V)} (h : OnLine T) (w : Homot V)
    (m : ∀ g ∈ S, ∃ t ∈ T, g = t*w) : OnLine S := by
  obtain ⟨a,b,p,v,l⟩ := h
  refine ⟨a*w.scale,b*w.scale,p+a • w.offset,v+b • w.offset,?_⟩
  intro g hg
  obtain ⟨d,hd,rfl⟩ := m g hg
  obtain ⟨t,hs,ho⟩ := l d hd
  refine ⟨t,by rw [mul_scale,hs]; ring,?_⟩
  rw [mul_offset,ho,hs,add_smul,mul_smul,smul_add]
  ac_rfl

/-- Control collinear subsets of B using a bound on the product A B. -/
theorem thin_of_small {A B : Finset (Homot V)} {k K : ℕ} (ha : A.Nonempty)
    (cap : Thin A⁻¹ k) (small : (A*B).card ≤ K*A.card) : Thin B (k*K) := by
  intro T sub col
  let f := fun z : Homot V × Homot V => z.1*z.2
  have bound : (A ×ˢ T).card ≤ k*((A ×ˢ T).image f).card := by
    apply card_le_mul_card_image
    intro w _
    let F := (A ×ˢ T).filter fun z => f z = w
    let U := F.image fun z => z.1⁻¹
    have inj : Set.InjOn (fun z : Homot V × Homot V => z.1⁻¹) (↑F) := by
      rintro ⟨a,t⟩ h ⟨x,y⟩ h' e
      obtain rfl := (inv_injective (show a⁻¹ = x⁻¹ from e))
      have z : a*t = a*y := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
      rw [mul_left_cancel z]
    change F.card ≤ k
    rw [← card_image_of_injOn inj]
    refine cap U ?_ (onLine_right col w⁻¹ ?_)
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact mem_inv.mpr ⟨z.1,(mem_product.mp (mem_filter.mp hz).1).1,rfl⟩
    · intro g hg
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      obtain ⟨hm,e⟩ := mem_filter.mp hz
      exact ⟨z.2,(mem_product.mp hm).2,by rw [← e]; dsimp [f]; group⟩
  have incl : (A ×ˢ T).image f ⊆ A*B := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact mul_mem_mul (mem_product.mp hz).1 (sub (mem_product.mp hz).2)
  rw [card_product] at bound
  apply Nat.le_of_mul_le_mul_left _ ha.card_pos
  exact (bound.trans (Nat.mul_le_mul_left _ ((card_le_card incl).trans small))).trans_eq (by ring)

end
end Homot
end OrchardRoots
