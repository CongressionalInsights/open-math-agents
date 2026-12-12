import PointList

/-!
# At a point with fewer than two degrees of freedom a single reading fixes both components
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

variable {I J : Type} {x u v : I → P} {y : J → ℝ} {i : I}

def Admits (x : I → P) (y : J → ℝ) (u : I → P) := preserves x u ∧ Frozen x y u

lemma Admits.combine (h : Admits x y u) (k : Admits x y v) (s t : ℝ) :
    Admits x y (s • u + t • v) := by
  constructor
  · intro a b c e
    have h₁ := h.1 a b c e
    have h₂ := k.1 a b c e
    simp only [tangent,rate,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] at h₁ h₂ ⊢
    linear_combination s*h₁ + t*h₂
  intro j b l e
  have a := h.2 j b l e
  have d := k.2 j b l e
  fin_cases b <;> simp [atPt] at a d ⊢ <;> simp [a,d]

lemma span_pair (h : Admits x y u) (k : Admits x y v)
    (ind : wedge (u i) (v i) ≠ 0) : Available x y i := by
  intro w
  let s := wedge w (v i) / wedge (u i) (v i)
  let t := wedge (u i) w / wedge (u i) (v i)
  have c := h.combine k s t
  refine ⟨_,c.1,c.2,?_⟩
  apply Prod.ext <;> simp only [Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,s,t] <;> field_simp <;> unfold wedge <;> ring

def Pins (x : I → P) (y : J → ℝ) (i : I) (b : Fin 2) :=
  ∀ u, Admits x y u → atPt (u i) b = 0 → u i = 0

lemma pins (notFull : ¬ Available x y i) : ∃ b, Pins x y i b := by
  by_contra! no
  have one (b : Fin 2) : ∃ u, Admits x y u ∧ atPt (u i) b = 0 ∧ u i ≠ 0 := by
    simpa [Pins] using no b
  obtain ⟨u,a,h,g⟩ := one 0
  obtain ⟨v,b,k,f⟩ := one 1
  change (u i).1 = 0 at h
  change (v i).2 = 0 at k
  have a' : (u i).2 ≠ 0 := fun e => g (Prod.ext h e)
  have b' : (v i).1 ≠ 0 := fun e => f (Prod.ext e k)
  exact notFull (span_pair a b (by simp [wedge,h,a',b']))

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.span_pair
#print axioms OrchardRoots.Freeze.pins
