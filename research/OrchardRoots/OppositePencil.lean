import TrackLocus
import PlaneBezout

/-!
# A pencil on one side rules out many transversal axes on the other
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {g : Pencil} {F : Curve}

def guided (g : Pencil) : Scan P where
  vec t := ⟨t.1 • g.head,t.1*g.scale⟩
  rate t := t.2
  weight _ _ := 1

def aim (t : P) : ℝ := t.2 * t.1^2

lemma guided_query (g : Pencil) (t p : P) :
    (guided g).query p t = ⟨p,t.1 • g.atPt p,t.2⟩ := by
  simp only [Scan.query,guided,Pencil.atPt,smul_sub,mul_smul]

lemma one_vector (v0 : v ≠ 0) (w0 : w ≠ 0) (e : wedge v w = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ w = t • v := by
  suffices ∃ t : ℝ, w = t • v by
    obtain ⟨t,rfl⟩ := this
    exact ⟨t,fun h => w0 (h ▸ zero_smul _ _),rfl⟩
  unfold wedge at e
  by_cases a : v.1 = 0
  · rw [a,zero_mul,zero_sub,neg_eq_zero] at e
    have b : v.2 ≠ 0 := fun h => v0 (Prod.ext a h)
    refine ⟨w.2/v.2,Prod.ext ?_ ?_⟩
    · change w.1 = _ * v.1
      rw [a,mul_zero,(mul_eq_zero.mp e).resolve_left b]
    exact (div_mul_cancel₀ _ b).symm
  refine ⟨w.1/v.1,Prod.ext (div_mul_cancel₀ _ a).symm ?_⟩
  change w.2 = w.1 / v.1 * v.2
  field_simp
  linear_combination e

lemma guided_has (v : a.good) (nonzero : g.atPt a.base ≠ 0) (c : g.carries a) :
    ∃ t, (guided g).query a.base t = a ∧ aim t ≠ 0 := by
  obtain ⟨r,n,h⟩ := one_vector nonzero v.1 c
  exact ⟨(r,a.time),by rw [guided_query];change Axis.mk _ (r • _) _ = _;rw [←h],
    mul_ne_zero v.2.1 (pow_ne_zero _ n)⟩

lemma guided_meet (g : Pencil) (b : Axis) (t : P) (h : ℝ) :
    meet ((guided g).query (b.base + h • b.dir) t) b =
      h*(1-b.time)*(wedge (g.atPt b.base) b.dir)^2 * aim t := by
  have sc (u v : P) : wedge (t.1 • u) v = t.1 * wedge u v := by
    simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  rw [guided_query,meet_on,sc,pencil_along]
  unfold aim
  ring

lemma guided_on (hb : b.good) (no : ¬g.carries b) (j : scores b ∈ generated scores H)
    (on : b.through p) (ne : p ≠ b.base) :
    (guided g).inc H p aim := by
  obtain ⟨h,rfl⟩ := on
  have hn : h ≠ 0 := fun e => ne (by rw [e,zero_smul,add_zero])
  have nz := mul_ne_zero hn (sub_ne_zero.mpr hb.2.2.symm)
  have w : wedge (g.atPt b.base) b.dir ≠ 0 := no
  apply inject_scale (mul_ne_zero nz (pow_ne_zero 2 w))
  have v := in_test (guided g) (b.base + h • b.dir) 0 j
  simp only [guided_meet,show (guided g).weight 0 = fun _ => 1 from rfl,one_mul] at v
  exact v

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.one_vector
#print axioms OrchardRoots.Track.guided_has
#print axioms OrchardRoots.Track.guided_on
