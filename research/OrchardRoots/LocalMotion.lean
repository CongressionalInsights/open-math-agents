import LocalConic

/-!
# A mandatory endpoint equation off the pivot curve
-/

namespace OrchardRoots.Local
open Motion Web OrchardRoots.Cross Finset MvPolynomial
open scoped Classical
noncomputable section

variable {ι : Type} {x u v : ι → P}

def Enough {r : ℕ} (G : Curve) (a : P) (k : ℕ) (Y : Fin r → P) : Prop :=
  Capped (univ.image Y) k ∧ 2*k+12 < (univ.image Y).card ∧ value G a ≠ 0

lemma no_motion {r : ℕ} {G : Curve} {b : Fin (r+1) → ι → P} {Y : Fin (r+1) → P}
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fr : Frame G b x Y) {k : ℕ} (hk : 0 < k) (gd : G.totalDegree ≤ 6)
    (zero : Enough G (x i) k Y) (du : u i = (1,0)) (dv : v i = (0,1))
    (a : ∀ t, Reply x (b t) (mark G (Y t)) u)
    (c : ∀ t, Reply x (b t) (mark G (Y t)) v) : False := by
  have gone (t : ι) : quad x u v i t = 0 := by
    refine through_fixed zero.1 hk (quad_degree ..) gd ?_ ?_ zero.2.1
      (quad_zero_left ..) zero.2.2
    · intro q hq
      obtain ⟨h,_,rfl⟩ := mem_image.mp hq
      obtain ⟨reg,_,o⟩ := fr h
      exact vanishes o reg.2 (a h) (c h) i t
    intro q hq
    obtain ⟨h,_,rfl⟩ := mem_image.mp hq
    exact (fr h).1.1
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

theorem off_guide [Finite ι] (r k : ℕ) (hk : 0 < k) (i j l : ι) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    ∃ D : ℕ, ∀ G : Curve, G.totalDegree ≤ 6 → ∀ b : Fin (r+1) → ι → P,
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ x Y, Frame G b x Y → Enough G (x i) k Y → value F (x i) = 0 := by
  by_contra! fail
  choose G deg b h using fail
  let S := fun n => {x | ∃ Y, Frame (G n) (b n) x Y ∧ Enough (G n) (x i) k Y}
  have esc (n : ℕ) (F : Curve) (nf : F ≠ 0) (fd : F.totalDegree ≤ n) :
      ∃ x ∈ S n, value F (x i) ≠ 0 := by
    obtain ⟨x,Y,fr,eq,w⟩ := h n F nf fd
    exact ⟨x,⟨Y,fr,eq⟩,w⟩
  obtain ⟨x,hx,g⟩ := generic S (fun x => atPt (x i)) esc
  change ∀ s, ∃ Y, Frame (G (cost s)) (b (cost s)) (x s) Y ∧
    Enough (G (cost s)) (x s i) k Y at hx
  choose Y fr eq using hx
  obtain ⟨u,hu⟩ := frame_motion x Y G b deg fr i g (1,0)
  obtain ⟨v,hv⟩ := frame_motion x Y G b deg fr i g (0,1)
  obtain ⟨s,⟨a,e⟩,c,f⟩ := (hu.and hv).exists
  exact no_motion i j l ij il jl (fr s) hk (deg _) (eq s) a c e f

end
end OrchardRoots.Local

#print axioms OrchardRoots.Local.off_guide
