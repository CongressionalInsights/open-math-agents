import FanRectangle
import DenseRecovery

/-!
# The induced cross pairs contain a large sample of high minimum degree
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Track (Busy supports)

def rate (K : ℕ) := 338*K

lemma Rectangle.prune (a : Rectangle S x z V K m B U) (mp : 0 < m) :
    ∃ G ⊆ U, ∃ H ⊆ B, supports B H G ∧ Busy H G (rate K) ∧
      G.Nonempty ∧ m ≤ 2*K*H.card := by
  obtain ⟨G,g,H,b,t,busy,cost,_⟩ :=
    Track.dense_restriction a.sub (rate K)
  have bound : B.card^2 ≤ 169*m^2 := (Nat.pow_le_pow_left a.small 2).trans_eq (by ring)
  have aux : m^2 ≤ 2*K*G.card := by
    have lo := Nat.mul_le_mul_left 338 a.mass
    unfold rate at cost
    rw [←mul_assoc] at lo
    have w := (lo.trans cost).trans (Nat.add_le_add_left bound _)
    rw [mul_assoc 338] at w
    rw [mul_assoc 2]
    omega
  have sub : ∀ l ∈ G, l ∈ four H := fun _ e => (t _ e).1
  have ne := Motion.dense_nonempty mp aux
  have max : G.card ≤ H.card^2 := by
    have lim := (pair_bound sub).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    rw [sq]; omega
  refine ⟨G,g,H,b,t,busy,ne,?_⟩
  by_contra! e
  have no := Nat.pow_lt_pow_left e (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow] at no
  exact no.not_ge ((aux.trans (Nat.mul_le_mul_left _ max)).trans
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)))

lemma Rectangle.xy (a : Rectangle S x z V K m B U) (p : Trio S T y x z)
    (ta : U ⊆ T) {G : Finset Line} {H : Finset ℝ²}
    (gu : G ⊆ U) (sup : supports B H G) (e : l ∈ G) :
    x l ∈ V.image x ∩ H ∧ z l ∈ V.image z ∩ H := by
  obtain ⟨xc,zc,xb,zb⟩ := a.marked l (gu e)
  have keep := (sup _ e).2
  exact ⟨mem_inter.mpr ⟨xc,keep _ xb (p.first _ (ta (gu e))).2⟩,
    mem_inter.mpr ⟨zc,keep _ zb (p.last _ (ta (gu e))).2⟩⟩

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.Rectangle.prune
