import JoinSpeed

/-!
# Using the two parameters of the line as independent coordinates
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def cut (u v : L) (p : Mark L) := p.1.2 = u*p.1.1+v

def normAt (u : L) (p : Mark L) := p.2.1+u*p.2.2

variable {p q r : Mark L} {u v : L} {H E : Derivation K L L}

lemma Join.chart (j : Join p q r) :
    ∃ u v, cut u v p ∧ cut u v q ∧ cut u v r := by
  let u := (p.1.2-q.1.2)/(p.1.1-q.1.1)
  refine ⟨u,q.1.2-u*q.1.1,?_,?_,?_⟩
  · unfold cut u
    have := sub_ne_zero.mpr j.pq
    field_simp
    ring
  · unfold cut
    ring
  unfold cut u
  have := sub_ne_zero.mpr j.pq
  have e := j.inc
  unfold area at e
  field_simp
  linear_combination e

lemma pitch_eq (p : Mark L) (cq : cut u v q) (cr : cut u v r) :
    pitch p q r = normAt u p * (r.1.1-q.1.1) := by
  unfold cut at cq cr
  unfold pitch normAt
  rw [cr,cq]
  ring

lemma normal_ne (e : pitch p q r ≠ 0) (cq : cut u v q) (cr : cut u v r) :
    normAt u p ≠ 0 := by
  rw [pitch_eq p cq cr] at e
  exact left_ne_zero_of_mul e

lemma cut.rule (cp : cut u v p) (g : Guided K p) (H : Derivation K L L) :
    normAt u p * H p.1.1 = -p.2.2 * (p.1.1 * H u + H v) := by
  have e := congrArg H cp
  rw [map_add,leibniz,smul_eq_mul,smul_eq_mul] at e
  unfold normAt
  linear_combination g.normal H - p.2.2*e

def AssignPair (K : Type*) [Field K] [Algebra K L] (x y : L) :=
  ∀ a b : L, ∃ H : Derivation K L L, H x = a ∧ H y = b

lemma assign_line (f : AssignPair K p.1.1 r.1.1) (j : Join p q r)
    (g : Guided K p) (l : Guided K r)
    (cp : cut u v p) (cq : cut u v q) (cr : cut u v r) : AssignPair K u v := by
  have np := normal_ne j.left cq cr
  have nr := normal_ne j.right cq cp
  obtain ⟨F,f1,f2⟩ := f 1 1
  have np' : p.2.2 ≠ 0 := by
    intro e
    apply np
    have h := cp.rule g F
    rwa [f1,mul_one,e,neg_zero,zero_mul] at h
  have nr' : r.2.2 ≠ 0 := by
    intro e
    apply nr
    have h := cr.rule l F
    rwa [f2,mul_one,e,neg_zero,zero_mul] at h
  intro a b
  obtain ⟨H,hp,hr⟩ := f ((-p.2.2*(p.1.1*a+b))/normAt u p) ((-r.2.2*(r.1.1*a+b))/normAt u r)
  have e := cp.rule g H
  have t := cr.rule l H
  rw [hp,mul_div_cancel₀ _ np] at e
  rw [hr,mul_div_cancel₀ _ nr] at t
  have e1 := mul_left_cancel₀ (neg_ne_zero.mpr np') e
  have e2 := mul_left_cancel₀ (neg_ne_zero.mpr nr') t
  have a' : H u = a := by
    apply (mul_left_cancel₀ (sub_ne_zero.mpr j.pr))
    linear_combination e2 - e1
  exact ⟨H,a',by rw [a'] at e1; exact (add_left_cancel e1).symm⟩

lemma along_cut (ev : Vertical u v E) (cp : cut u v p) (g : Guided K p)
    (ne : normAt u p ≠ 0) : Along u v E p.1.1 := by
  intro H
  apply mul_left_cancel₀ ne
  have e := cp.rule g E
  rw [ev.eu,ev.ev,mul_zero,zero_add,mul_one] at e
  linear_combination cp.rule g H - (p.1.1 * H u + H v)*e

def attached (K : Type*) [Field K] [Algebra K L] (p : Mark L) (s : L) :=
  ∀ H : Derivation K L L, Rest H p → H s = 0

lemma link_cut {s : L} (ev : Vertical u v E) (cp : cut u v p) (g : Guided K p)
    (ne : normAt u p ≠ 0) (hs : attached K p s) (ns : s ≠ 0) :
    Link u v E (p.1.1 * (normAt u p * s)⁻¹) ((normAt u p * s)⁻¹) := by
  intro H
  let k := p.1.1*H u + H v
  let M := H - k • E
  have a : M p.1.1 = 0 := by
    change H p.1.1 - k * E p.1.1 = 0
    exact sub_eq_zero.mpr (along_cut ev cp g ne H)
  have b : M p.1.2 = 0 := by
    have e := congrArg M cp
    rw [map_add,leibniz,smul_eq_mul,smul_eq_mul,a] at e
    change M p.1.2 = u*0 + p.1.1*(H u-k*E u) + (H v-k*E v) at e
    rw [e,ev.eu,ev.ev]
    unfold k
    ring
  have e := g.still M ⟨a,b⟩
  have eq : M ((normAt u p * s)⁻¹) = H u * (normAt u p * s)⁻¹ * E p.1.1 := by
    have eu : M u = H u := by
      change H u-k*E u = H u
      rw [ev.eu,mul_zero,sub_zero]
    have r := cp.rule g E
    rw [ev.eu,ev.ev,mul_zero,zero_add,mul_one] at r
    have eq : M (normAt u p) = -normAt u p * E p.1.1 * H u := by
      unfold normAt
      rw [map_add,leibniz,e.2.1,e.2.2,eu,smul_eq_mul,smul_eq_mul]
      unfold normAt at r
      linear_combination H u*r
    rw [leibniz_inv,leibniz,eq,hs M ⟨a,b⟩,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    field_simp
    ring
  change H _ - k * E _ = _ at eq
  rw [leibniz,smul_eq_mul,smul_eq_mul]
  unfold k at eq
  linear_combination eq

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.assign_line
#print axioms OrchardRoots.Web.link_cut
