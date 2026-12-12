import SixteenMarks
import Spatial

/-!
# Menelaus as a separated weight identity
-/

namespace OrchardRoots.Menelaus
open Finset
open scoped Classical
noncomputable section

open Motion (wedge wedge_smul wedge_smul')
open Spatial (Plane)
variable {a b c p q z : Plane} {s t α β : ℝ}

def Direct (a b p : Plane) (s : ℝ) :=
  ∃ α : ℝ, α ≠ 0 ∧ ∀ z, p-z = α • ((a-z)+s • (b-z))

lemma give_weight (ap : a ≠ p) (bp : b ≠ p) (col : p ∈ line[ℝ,a,b]) :
    ∃ s, s ≠ 0 ∧ Direct a b p s := by
  obtain ⟨t,u,w,_,e⟩ := Motion.coefficient bp ap col
  refine ⟨t/(1-t),div_ne_zero u w,1-t,w,?_⟩
  intro z
  rw [smul_add,smul_smul,mul_div_cancel₀ _ w]
  linear_combination (norm := module) -e

def weight (a b p : Plane) := if h : ∃ s, s ≠ 0 ∧ Direct a b p s then h.choose else 1

lemma weight_ne (a b p : Plane) : weight a b p ≠ 0 := by
  unfold weight
  split
  · exact (Exists.choose_spec ‹∃ s, s ≠ 0 ∧ Direct a b p s›).1
  exact one_ne_zero

lemma weight_ok (ap : a ≠ p) (bp : b ≠ p) (col : p ∈ line[ℝ,a,b]) :
    Direct a b p (weight a b p) := by
  have h := give_weight ap bp col
  rw [weight,dif_pos h]
  exact h.choose_spec.2

lemma compare (ab : wedge a b ≠ 0) (bc : wedge b c = 0)
    (pq : wedge (a+s • b) (a+t • c) = 0) : s • b = t • c := by
  apply sub_eq_zero.mp
  apply Fixed.independent ab
  · simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at pq bc ⊢
    linear_combination pq - s*t*bc
  simp only [wedge,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at bc ⊢
  linear_combination t*bc

theorem identity (ab : wedge (a-z) (b-z) ≠ 0) (bc : wedge (b-z) (c-z) = 0)
    (pq : wedge (p-z) (q-z) = 0) (u : Direct a b p s) (v : Direct a c q t) :
    s • (b-z) = t • (c-z) := by
  obtain ⟨α,a0,x⟩ := u
  obtain ⟨β,b0,y⟩ := v
  rw [x,y,wedge_smul,wedge_smul'] at pq
  exact compare ab bc ((mul_eq_zero.mp ((mul_eq_zero.mp pq).resolve_left a0)).resolve_left b0)

end
end OrchardRoots.Menelaus

#print axioms OrchardRoots.Menelaus.give_weight
#print axioms OrchardRoots.Menelaus.weight_ok
#print axioms OrchardRoots.Menelaus.compare
#print axioms OrchardRoots.Menelaus.identity
