import ChoosePivots

/-!
# Two motions in the tangent direction force all the ray quadratics to vanish
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {ι : Type} {x z u v : ι → P} {s : ι → ℝ} {p : Mark ℝ} {w : P}

def Reply (x z : ι → P) (p : Mark ℝ) (u : ι → P) : Prop :=
  ∃ w : P, p.2.1*w.1 + p.2.2*w.2 = 0 ∧
    ∀ i, wedge (u i-w) (z i-p.1) = wedge (x i-p.1) w

lemma answer {y : P} (o : Cell x z y s) (i : ι)
    (e : wedge (u i-w) (z i-y) = wedge (x i-y) w) :
    wedge (x i-y) w = s i * wedge (x i-y) (u i) := by
  rw [(o.on i).1,(o.on i).2,wedge_smul',wedge_smul,wedge_swap] at e
  rw [(o.on i).1,wedge_smul,wedge_smul]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at e ⊢
  linear_combination (s i-1) * e

lemma vanishes (o : Cell x z p.1 s) (nz : p.2 ≠ 0) (a : Reply x z p u)
    (b : Reply x z p v) (i j : ι) : value (quad x u v i j) p.1 = 0 := by
  obtain ⟨w,hw,h⟩ := a
  obtain ⟨t,ht,g⟩ := b
  have det : wedge w t = 0 := by
    unfold wedge
    by_cases l : p.2.1 = 0
    · have m : p.2.2 ≠ 0 := fun e => nz (Prod.ext l e)
      apply (mul_eq_zero.mp (show p.2.2 * (w.1*t.2-w.2*t.1) = 0 by
        linear_combination w.1 * ht - t.1 * hw)).resolve_left m
    exact (mul_eq_zero.mp (show p.2.1 * (w.1*t.2-w.2*t.1) = 0 by
      linear_combination t.2 * hw - w.2 * ht)).resolve_left l
  rw [quad_eval]
  apply (mul_eq_zero.mp (show s i * s j * wedge (ray x u v p.1 i) (ray x u v p.1 j) = 0 from
    ?_)).resolve_left (mul_ne_zero (o.nz i) (o.nz j))
  calc
    _ = (s i * wedge (x i-p.1) (u i)) * (s j * wedge (x j-p.1) (v j)) -
        (s i * wedge (x i-p.1) (v i)) * (s j * wedge (x j-p.1) (u j)) := by
          unfold ray
          rw [wedge]
          ring
    _ = wedge (x i-p.1) (x j-p.1) * wedge w t := by
      rw [← answer o i (h i),← answer o j (g j),← answer o i (g i),← answer o j (h j)]
      unfold wedge
      ring
    _ = 0 := by rw [det,mul_zero]

lemma silent (o : Cell x z p.1 s) (e : Reply x z p u)
    (i j l : ι) (jl : j ≠ l) (hj : u j = 0) (hl : u l = 0) :
    wedge (x i-p.1) (u i) = 0 := by
  obtain ⟨w,_,h⟩ := e
  have a := syzygy (x i-p.1) (x j-p.1) (x l-p.1) w
  rw [answer o i (h i),answer o j (h j),answer o l (h l),hj,hl] at a
  have z0 (v : P) : wedge v 0 = 0 := by simp [wedge]
  simp only [z0,mul_zero,zero_mul,add_zero] at a
  exact (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (o.sep j l jl))).resolve_left (o.nz i)

lemma no_pair {r : ℕ} {G : Curve} {b : Fin (r+1) → ι → P} {Y : Fin (r+1) → P}
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fr : Frame G b x Y) (zero : restDim Y = 0) (du : u i = (1,0)) (dv : v i = (0,1))
    (a : ∀ t, Reply x (b t) (mark G (Y t)) u)
    (c : ∀ t, Reply x (b t) (mark G (Y t)) v) : False := by
  have gone (t : ι) : quad x u v i t = 0 := by
    apply conic_zero zero (quad_degree ..)
    intro h
    obtain ⟨reg,_,o⟩ := fr h
    exact vanishes o reg.2 (a h) (c h) i t
  obtain ⟨_,_,o⟩ := fr 0
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv (gone j)
  obtain ⟨lu,lv⟩ := frozen (o.distinct.ne il) du dv (gone l)
  have h := silent o (a 0) i j l jl ju lu
  have g := silent o (c 0) i j l jl jv lv
  rw [du] at h
  rw [dv] at g
  change wedge (x i-Y 0) _ = _ at h g
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at h g
  exact o.apart ij (sub_eq_zero.mp (Prod.ext g h))

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.no_pair
