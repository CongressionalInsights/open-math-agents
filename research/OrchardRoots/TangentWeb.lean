import LineChart

/-!
# A tangent match with a separate reference on either side forces a cubic
-/

namespace OrchardRoots.Web
open Derivation
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable {p q r w : Mark L} {s t : L} {u v : L} {E : Derivation K L L}

lemma Link.neg (a : Link u v E s t) : Link u v E (-s) (-t) := by
  intro H
  rw [map_neg,map_neg,map_neg,a H]
  ring

lemma Match.flip (a : Match p q r s t) : Match r q p t s := Eq.symm a

lemma Match.attach (f : Match p q r s t) (j : Join p q r)
    (a : Guided K p) (b : Guided K q)
    (c : ∀ H : Derivation K L L, Quiet H r) (h : Fixed K t) : attached K p s := by
  intro H hp
  exact f.rest j (a.still H hp) (j.pivot_rest b hp (c H).1) (c H) (h H)

lemma Match.balance (a : Match p q r s t)
    (j : Join p q r) (cp : cut u v p) (cq : cut u v q) (cr : cut u v r)
    (ns : s ≠ 0) (nt : t ≠ 0) :
    (p.1.1-q.1.1)*(normAt u p*s)⁻¹ + (r.1.1-q.1.1)*(-(normAt u r*t)⁻¹) = 0 := by
  have np := normal_ne j.left cq cr
  have nr := normal_ne j.right cq cp
  unfold Match at a
  rw [pitch_eq _ cq cr,pitch_eq _ cq cp] at a
  field_simp
  linear_combination -a

theorem cubic_of_match [CharZero L] (j : Join p q r)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (ns : s ≠ 0) (nt : t ≠ 0) (a : attached K p s) (b : attached K r t)
    (e : Match p q r s t) : CubicAt K p.1.1 p.1.2 := by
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
  rw [show p.1.2 = u*p.1.1+v from cp]
  exact inverse_abel vert ⟨D,du⟩ (along_cut vert cp g np)
    (along_cut vert cq l nq) (along_cut vert cr m nr) j.pq j.pr
    (inv_ne_zero (mul_ne_zero np ns)) (link_cut vert cp g np a ns) d bc

/-- The three joins that remain after fixing the far corner of a square.
Here w and z are fixed reference points, and i and j are the associated
reference speeds. -/
structure Corner (p q r d b w z : Mark L) (s t i j : L) : Prop where
  base : Join p q r
  west : Join p d w
  east : Join r b z
  ns : s ≠ 0
  nt : t ≠ 0
  agree : Match p q r s t
  left : Match p d w s i
  right : Match r b z t j

theorem Corner.cubic [CharZero L] {d b z : Mark L} {i j : L}
    (o : Corner p q r d b w z s t i j)
    (x : AssignPair K p.1.1 r.1.1) (g : Guided K p) (l : Guided K q) (m : Guided K r)
    (gd : Guided K d) (gb : Guided K b)
    (cw : ∀ H : Derivation K L L, Quiet H w)
    (cz : ∀ H : Derivation K L L, Quiet H z)
    (ci : Fixed K i) (cj : Fixed K j) : CubicAt K p.1.1 p.1.2 :=
  cubic_of_match o.base x g l m o.ns o.nt (o.left.attach o.west g gd cw ci)
    (o.right.attach o.east m gb cz cj) o.agree

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.cubic_of_match
#print axioms OrchardRoots.Web.Corner.cubic
