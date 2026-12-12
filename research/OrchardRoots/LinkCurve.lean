import Oblique

/-!
# Paired joins between two curves give a bounded-degree correspondence
-/

namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section


variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p q r a b : Mark L}

lemma carries_motion (left : Join p q r) (right : Join a b r)
    (hp : Guided K p) (hr : Guided K r) (ha : Guided K a) (H : Derivation K L L)
    (hq : Rest H q) (hb : Rest H b) (move : H p.1.1 ≠ 0) : a.2.2 = 0 ∨ H a.1.1 ≠ 0 := by
  obtain ⟨s,hs⟩ := hp.speed left H
  obtain ⟨t,ht⟩ := hr.speed left.flip H
  obtain ⟨u,hu⟩ := ha.speed right H
  have ns : s ≠ 0 := fun e => move (by rw [hs.fst,e,mul_zero])
  have e : pitch p q r * s = pitch r q p * t := left.speeds hs hq ht
  have nt : t ≠ 0 := fun z => mul_ne_zero left.left ns (e.trans (by rw [z,mul_zero]))
  have j : pitch a b r * u = pitch r b a * t := right.speeds hu hb ht
  have nu : u ≠ 0 := fun z => mul_ne_zero right.right nt (j.symm.trans (by rw [z,mul_zero]))
  by_cases nz : a.2.2 = 0
  · exact .inl nz
  exact .inr (by rw [hu.fst];exact mul_ne_zero (neg_ne_zero.mpr nz) nu)

lemma dependent (left : Join p q r) (right : Join a b r)
    (hp : Guided K p) (hr : Guided K r) (ha : Guided K a)
    (hq : ∀ H : Derivation K L L, Quiet H q) (hb : ∀ H : Derivation K L L, Quiet H b) :
    ¬ AssignPair K p.1.1 a.1.1 := by
  intro z
  obtain ⟨H,u,v⟩ := z 1 0
  obtain ⟨J,_,w⟩ := z 0 1
  have e := (carries_motion left right hp hr ha H (hq H).1 (hb H).1
    (by rw [u];exact one_ne_zero)).resolve_right (not_not.mpr v)
  obtain ⟨s,h⟩ := ha.speed right J
  exact one_ne_zero (w.symm.trans (by rw [h.fst,e,neg_zero,zero_mul]))

def jointSet (F G : Curve) (q b : Mark ℝ) : Set (Mark ℝ × Mark ℝ × Mark ℝ) :=
  {x | Join x.1 q x.2.2 ∧ Join x.2.1 b x.2.2 ∧
    meets F x.1 ∧ meets F x.2.1 ∧ meets G x.2.2}

/-- No degree assumption on the two pivots. The same polynomial
works for every regular linked pair through them. -/
theorem joint_equation (d : ℕ) : ∃ m : ℕ, ∀ F G : Curve,
    F.totalDegree ≤ d → G.totalDegree ≤ d → ∀ q b : Mark ℝ,
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ m ∧
      ∀ a ∈ jointSet F G q b, value f (a.1.1.1,a.2.1.1.1) = 0 := by
  by_contra! h
  choose F G df dg q b no using h
  obtain ⟨x,hx,ind⟩ := generic (fun n => jointSet (F n) (G n) (q n) (b n))
    (fun a => atPt (a.1.1.1,a.2.1.1.1)) no
  apply dependent (across_join (p := fun s => (x s).1) (q := q ∘ cost)
    (r := fun s => (x s).2.2) fun s => (hx s).1)
    (across_join (p := fun s => (x s).2.1) (q := b ∘ cost) (r := fun s => (x s).2.2)
      fun s => (hx s).2.1)
    (guide F df fun s => (hx s).2.2.1) (guide G dg fun s => (hx s).2.2.2.2)
    (guide F df fun s => (hx s).2.2.2.1) (quiet_const q) (quiet_const b)
  intro v w
  obtain ⟨H,hH⟩ := assign ind ![v,w]
  exact ⟨H,hH 0,hH 1⟩

end
end OrchardRoots.Cross

#print axioms OrchardRoots.Cross.joint_equation
