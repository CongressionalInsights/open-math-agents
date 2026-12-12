import PivotResponse

/-!
# Rows with enough fixed columns and guided pivots satisfy a uniform curve equation
-/

namespace OrchardRoots.Web
open Motion Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type} {r d : ℕ}

lemma represented (p : Pt Limit) :
    ∃ v : Tests → P, sample (fun s => (v s).1) = p.1 ∧ sample (fun s => (v s).2) = p.2 := by
  have rep (a : Limit) : ∃ v, sample v = a := Germ.inductionOn a fun v => ⟨v,rfl⟩
  obtain ⟨v,hv⟩ := rep p.1
  obtain ⟨w,hw⟩ := rep p.2
  exact ⟨fun s => (v s,w s),hv,hw⟩

lemma prove_reply [Finite ι] (x u : Tests → ι → P) (z : ℕ → ι → P) (p : Tests → Mark ℝ)
    (on : ∀ s i, wedge (x s i-(p s).1) (z (cost s) i-(p s).1) = 0)
    (H : Derivation Base Limit Limit) (g : Guided Base (takeMark p))
    (v : ∀ i, (sampled u i).1 = H (sampled x i).1 ∧ (sampled u i).2 = H (sampled x i).2) :
    ∀ᶠ s in along, Reply (x s) (z (cost s)) (p s) (u s) := by
  obtain ⟨w,h,k⟩ := represented (H (takeMark p).1.1,H (takeMark p).1.2)
  have normal : ∀ᶠ s in along, (p s).2.1*(w s).1 + (p s).2.2*(w s).2 = 0 := by
    apply (Germ.coe_eq (g := fun _ => 0)).mp
    change (takeMark p).2.1*sample (fun s => (w s).1) +
      (takeMark p).2.2*sample (fun s => (w s).2) = 0
    rw [h,k]
    exact g.normal H
  have reply : ∀ᶠ s in along, ∀ i, wedge (u s i-w s) (z (cost s) i-(p s).1) =
      wedge (x s i-(p s).1) (w s) := by
    refine eventually_all.mpr fun i => ?_
    let y := (takeMark p).1
    let b := sampled (z ∘ cost) i
    let t : Pt Limit := (sample (fun s => (w s).1),sample (fun s => (w s).2))
    have a : H b.1 = 0 := fixed_sample (fun n => (z n i).1) H
    have c : H b.2 = 0 := fixed_sample (fun n => (z n i).2) H
    have e : wedge (sampled x i-y) (b-y) = 0 := by
      change sample (fun s => wedge (x s i-(p s).1) (z (cost s) i-(p s).1)) = 0
      exact (Germ.coe_eq (g := fun _ => 0)).mpr (Eventually.of_forall fun s => on s i)
    have m := congrArg H e
    apply Germ.coe_eq.mp
    change wedge (sampled u i-t) (b-y) = wedge (sampled x i-y) t
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,map_sub,Derivation.leibniz,
      smul_eq_mul,a,c,map_zero] at m
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,t,(v i).1,(v i).2,h,k]
    change (H (sampled x i).1-H y.1)*(b.2-y.2) - (H (sampled x i).2-H y.2)*(b.1-y.1) =
      ((sampled x i).1-y.1)*H y.2 - ((sampled x i).2-y.2)*H y.1
    linear_combination m
  filter_upwards [normal,reply] with s a b
  exact ⟨w s,a,b⟩

lemma frame_motion [Finite ι] (x : Tests → ι → P) (Y : Tests → Fin r → P)
    (G : ℕ → Curve) (b : ℕ → Fin r → ι → P) (deg : ∀ n, (G n).totalDegree ≤ d)
    (fr : ∀ s, Frame (G (cost s)) (b (cost s)) (x s) (Y s)) (i : ι)
    (ind : AlgebraicIndependent Base (fun j => sample fun s => atPt (x s i) j)) (t : P) :
    ∃ u : Tests → ι → P, ∀ᶠ s in along, u s i = t ∧
      ∀ a, Reply (x s) (b (cost s) a) (mark (G (cost s)) (Y s a)) (u s) := by
  obtain ⟨H,h⟩ := assign ind (fun j => sample fun _ => atPt t j)
  choose v hv using fun j => represented (H (sampled x j).1,H (sampled x j).2)
  let u := fun s i => v i s
  have fst : ∀ᶠ s in along, (u s i).1 = t.1 :=
    (Germ.coe_eq (g := fun _ => t.1)).mp ((hv i).1.trans (h 0))
  have snd : ∀ᶠ s in along, (u s i).2 = t.2 :=
    (Germ.coe_eq (g := fun _ => t.2)).mp ((hv i).2.trans (h 1))
  refine ⟨u,Eventually.and ?_ (eventually_all.mpr ?_)⟩
  · filter_upwards [fst,snd] with s a b
    exact Prod.ext a b
  intro j
  let p := fun s => mark (G (cost s)) (Y s j)
  apply prove_reply x u (fun n => b n j) p _ H _ hv
  · intro s k
    obtain ⟨_,_,o⟩ := fr s j
    exact o.on.col k
  exact guide G deg (p := p) (fun s => ⟨(fr s j).1.1,rfl⟩)

theorem framed_curve [Finite ι] (r d : ℕ) (i j l : ι) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    ∃ D : ℕ, ∀ G : Curve, G.totalDegree ≤ d → ∀ b : Fin (r+1) → ι → P,
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ x Y, Frame G b x Y → restDim Y = 0 → value F (x i) = 0 := by
  by_contra! fail
  choose G deg b h using fail
  let S := fun n => {x | ∃ Y, Frame (G n) (b n) x Y ∧ restDim Y = 0}
  have esc (n : ℕ) (F : Curve) (nf : F ≠ 0) (fd : F.totalDegree ≤ n) :
      ∃ x ∈ S n, value F (x i) ≠ 0 := by
    obtain ⟨x,Y,fr,eq,w⟩ := h n F nf fd
    exact ⟨x,⟨Y,fr,eq⟩,w⟩
  obtain ⟨x,hx,g⟩ := generic S (fun x => atPt (x i)) esc
  change ∀ s, ∃ Y, Frame (G (cost s)) (b (cost s)) (x s) Y ∧ restDim Y = 0 at hx
  choose Y fr eq using hx
  obtain ⟨u,hu⟩ := frame_motion x Y G b deg fr i g (1,0)
  obtain ⟨v,hv⟩ := frame_motion x Y G b deg fr i g (0,1)
  obtain ⟨s,⟨a,e⟩,c,f⟩ := (hu.and hv).exists
  exact no_pair i j l ij il jl (fr s) (eq s) a c e f

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.framed_curve
