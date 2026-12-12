import TrackLocus

/-!
# Two independent squared factors generate every binary cubic
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}

abbrev Step := P × ℝ

def free : Scan Step where
  vec t := ⟨t.1,0⟩
  rate t := t.2
  weight j t := atPt t.1 j

def part (v h : P) (t : Step) : ℝ := t.2 * (wedge t.1 v)^2 * wedge t.1 h

def full (h : P) (t : Step) : ℝ := t.2 * (wedge t.1 h)^3

lemma two_vectors (e : wedge v w ≠ 0) (h : P) :
    ∃ a b : ℝ, h = a • v + b • w := by
  refine ⟨wedge h w / wedge v w, wedge v h / wedge v w,?_⟩
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> field_simp <;> unfold wedge <;> ring

theorem generate_cubic (e : wedge v w ≠ 0)
    (h : P) (f : ∀ u, free.inc H p (part v u)) (g : ∀ u, free.inc H p (part w u)) :
    free.inc H p (full h) := by
  obtain ⟨a,b,rfl⟩ := two_vectors e h
  have d : full (a • v + b • w) =
      (a^2) • part v (a • v + (3*b) • w) + (b^2) • part w (b • w + (3*a) • v) := by
    ext t
    simp only [full,part,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have add (a b : ℝ) (v w : P) :
        wedge t.1 (a • v + b • w) = a*wedge t.1 v + b*wedge t.1 w := by
      simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [add,add,add]
    ring
  rw [d]
  exact belongs.add (belongs.smul (f _) _) (belongs.smul (g _) _)

lemma direction (x : I → Axis) (s : Finset I) (good : ∀ i ∈ s, (x i).good) :
    ∃ h : P, ∀ i ∈ s, wedge (x i).dir h ≠ 0 := by
  obtain ⟨t,off⟩ := Infinite.exists_notMem_finset (s.image fun i => (x i).dir.2 / (x i).dir.1)
  refine ⟨(1,t),?_⟩
  intro i hi bad
  change (x i).dir.1 * t - (x i).dir.2 * 1 = 0 at bad
  by_cases e : (x i).dir.1 = 0
  · exact (good i hi).1 (Prod.ext e (by change (x i).dir.2 = 0;rw [e] at bad;linarith))
  exact off (mem_image.mpr ⟨i,hi,(div_eq_iff e).mpr (by linarith)⟩)

lemma free_pos (p : P) (t : Step) : free.query p t = ⟨p,t.1,t.2⟩ := by
  simp [Scan.query,free,Pencil.atPt]

lemma free_on (hb : b.good) (j : scores b ∈ generated scores H)
    (on : b.through p) (ne : p ≠ b.base) (y : P) :
    free.inc H p (part b.dir y) := by
  obtain ⟨h,rfl⟩ := on
  have hn : h ≠ 0 := fun e => ne (by rw [e,zero_smul,add_zero])
  have nz := mul_ne_zero hn (sub_ne_zero.mpr hb.2.2.symm)
  apply inject_scale nz
  have k := belongs.sub
    (belongs.smul (in_test free (b.base + h • b.dir) 0 j) y.2)
    (belongs.smul (in_test free (b.base + h • b.dir) 1 j) y.1)
  unfold Scan.inc
  convert k using 1
  ext t
  simp only [free_pos,meet_on,part,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have v0 : free.weight 0 t = t.1.1 := rfl
  have v1 : free.weight 1 t = t.1.2 := rfl
  rw [v0,v1]
  unfold wedge
  ring

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.generate_cubic
#print axioms OrchardRoots.Track.free_on
