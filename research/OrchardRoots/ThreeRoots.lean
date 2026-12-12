import SharedCubic

/-!
# Simultaneous cubic conclusion of the inverse Abel argument
-/

namespace OrchardRoots.Local
open OrchardRoots.Web
open scoped Classical
noncomputable section

open Derivation
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section
variable {E : Derivation K L L} {u v p q r s t w : L}

set_option maxHeartbeats 1250000 in
theorem abel_all [CharZero L] (ev : Vertical u v E)
    (du : ∃ H : Derivation K L L, H u = 1)
    (l : Along u v E p) (m : Along u v E q) (n : Along u v E r)
    (pq : p ≠ q) (pr : p ≠ r) (nz : s ≠ 0)
    (a : Link u v E (p*s) s) (c : Link u v E (r*w) w)
    (balance : (p-q)*s + (r-q)*w = 0) : Simul K p (u*p+v) q (u*q+v) r (u*r+v) := by
  let t := -s-w
  have zero : s+t+w=0 := by unfold t; ring
  have one : p*s+q*t+r*w=0 := by unfold t; linear_combination balance
  obtain ⟨d,nd,ed,hd⟩ := scale_exists du l m n pq pr nz a
    (last_weight a c zero one) c zero one
  refine descend_all (a := -(d*p*q*r)) (b := d*(p*q+p*r+q*r)) (c := -(d*(p+q+r)))
    ev du ?_ ?_ ?_ ?_ ed nd (by ring) (by ring) (by ring)
  all_goals
    intro H
    simp only [map_add,map_neg,map_zero,leibniz,smul_eq_mul,l H,m H,n H,hd H,ed]
    ring

end

variable {p q r w : Mark L} {s t : L}

theorem match_all [CharZero L] (j : Join p q r)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (ns : s ≠ 0) (nt : t ≠ 0) (a : attached K p s) (b : attached K r t)
    (e : Match p q r s t) : Simul K p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 := by
  obtain ⟨u,v,cp,cq,cr⟩ := j.chart
  have pair := assign_line x j g m cp cq cr
  obtain ⟨E,eu,ev⟩ := pair 0 1
  obtain ⟨D,du,_⟩ := pair 1 0
  have vert : Vertical u v E := ⟨eu,ev⟩
  have np := normal_ne j.left cq cr
  have nq := normal_ne j.center cp cr
  have nr := normal_ne j.right cq cp
  have bc := e.balance j cp cq cr ns nt
  have d := (link_cut vert cr m nr b nt).neg
  rw [← mul_neg] at d
  rw [show p.1.2 = u*p.1.1+v from cp, show q.1.2 = u*q.1.1+v from cq,
    show r.1.2 = u*r.1.1+v from cr]
  exact abel_all vert ⟨D,du⟩ (along_cut vert cp g np)
    (along_cut vert cq l nq) (along_cut vert cr m nr) j.pq j.pr
    (inv_ne_zero (mul_ne_zero np ns)) (link_cut vert cp g np a ns) d bc

theorem corner_all [CharZero L] {d b z : Mark L} {i j : L}
    (o : Corner p q r d b w z s t i j)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (gd : Guided K d) (gb : Guided K b)
    (cw : ∀ H : Derivation K L L, Quiet H w)
    (cz : ∀ H : Derivation K L L, Quiet H z)
    (ci : Fixed K i) (cj : Fixed K j) : Simul K p.1.1 p.1.2 q.1.1 q.1.2 r.1.1 r.1.2 :=
  match_all o.base x g l m o.ns o.nt (o.left.attach o.west g gd cw ci)
    (o.right.attach o.east m gb cz cj) o.agree

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.corner_all
