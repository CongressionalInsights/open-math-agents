import TranslateCubic

/-!
# The inverse Abel calculation for a triple of points

Two separated tangent velocities give the first two vanishing
moments. The next two moments determine the scale of the cubic.
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable {E : Derivation K L L} {u v p q r s t w : L}

def Along (u v : L) (E : Derivation K L L) (p : L) :=
  ∀ H : Derivation K L L, H p = (p * H u + H v) * E p

lemma Link.plus (a : Link u v E p s) (b : Link u v E q t) :
    Link u v E (p+q) (s+t) := by
  intro H
  rw [map_add,a H,b H,map_add,map_add]
  ring

lemma Link.moment (a : Along u v E p) (b : Link u v E (p*s) s) :
    Link u v E (p*(p*s)) (p*s) := by
  intro H
  simp only [leibniz,smul_eq_mul,a H,b H]
  ring

lemma Link.vert_zero (du : ∃ H : Derivation K L L, H u = 1)
    (h : Link u v E p 0) : E p = 0 := by
  obtain ⟨H,hu⟩ := du
  have e := h H
  rw [map_zero,map_zero,hu,one_mul,mul_zero,add_zero] at e
  exact e.symm

lemma Link.reciprocal (a : Link u v E (p*w) w) (ew : E w = 0) (nw : w ≠ 0) :
    ∀ H : Derivation K L L, H w⁻¹ = -H u * w⁻¹ * E p := by
  intro H
  rw [leibniz_inv,a H,leibniz,ew]
  simp only [smul_eq_mul]
  field_simp
  ring

set_option maxHeartbeats 720000 in
theorem scale_exists (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (b : Link u v E (q*t) t)
    (c : Link u v E (r*w) w)
    (zero : s+t+w=0) (one : p*s+q*t+r*w=0) :
    ∃ d : L, d ≠ 0 ∧ E d = 0 ∧ ∀ H : Derivation K L L, H d = -H u * d * E (p+q+r) := by
  have a' := a.moment l
  have b' := b.moment m
  have c' := c.moment n
  have first := (a'.plus b').plus c'
  have second := ((a'.moment l).plus (b'.moment m)).plus (c'.moment n)
  let W := p*(p*s)+q*(q*t)+r*(r*w)
  rw [one] at first
  have ew : E W = 0 := first.vert_zero du
  have nw : W ≠ 0 := by
    intro z
    apply mul_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr pq)) (sub_ne_zero.mpr pr)
    unfold W at z
    linear_combination z - (q+r)*one + q*r*zero
  have triple : p*(p*(p*s))+q*(q*(q*t))+r*(r*(r*w)) = (p+q+r)*W := by
    unfold W
    linear_combination -(p*q+p*r+q*r)*one + p*q*r*zero
  rw [triple] at second
  exact ⟨W⁻¹,inv_ne_zero nw,by rw [leibniz_inv,ew,smul_zero], second.reciprocal ew nw⟩

lemma last_weight (a : Link u v E (p*s) s) (b : Link u v E (r*w) w)
    (zero : s+t+w=0) (one : p*s+q*t+r*w=0) : Link u v E (q*t) t := by
  intro H
  have e := congrArg H zero
  have e' := congrArg E zero
  have g := congrArg E one
  simp only [map_add,map_zero] at e e' g
  linear_combination e - H u * g - H v * e' - a H - b H

set_option maxHeartbeats 1250000 in
theorem inverse_abel [CharZero L] (ev : Vertical u v E)
    (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (c : Link u v E (r*w) w)
    (balance : (p-q)*s + (r-q)*w = 0) : CubicAt K p (u*p+v) := by
  let t := -s-w
  have zero : s+t+w=0 := by unfold t; ring
  have one : p*s+q*t+r*w=0 := by unfold t; linear_combination balance
  obtain ⟨d,nd,ed,hd⟩ := scale_exists du l m n pq pr nz a
    (last_weight a c zero one) c zero one
  refine descend (a := -(d*p*q*r)) (b := d*(p*q+p*r+q*r)) (c := -(d*(p+q+r)))
    ev du ?_ ?_ ?_ ?_ ed nd (by ring)
  all_goals
    intro H
    simp only [map_add,map_neg,map_zero,leibniz,smul_eq_mul,l H,m H,n H,hd H,ed]
    ring

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.scale_exists
#print axioms OrchardRoots.Web.inverse_abel
