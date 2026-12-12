import KernelCluster

/-!
# A single scalar reading in any one record decodes the entire class
-/

namespace OrchardRoots.Freeze
open Finset Motion MvPolynomial Balance
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)
open History (Trio)

variable {S B : Finset ℝ²} {T U : Finset Sweep.Line} {x y z : Sweep.Line → ℝ²}
  {L : Sweep.Line} {m C M r : ℕ} {D : Finset (Rule (Fin r))}
variable {Y : Finset ℝ²} {a : Fin r → ℝ} {p : ↥B} {H : Sweep.Line}
variable {V : Finset Sweep.Line} {F : Finset (Rule (Option (Fin r)))} {K : Test B}

def Common (S Y : Finset ℝ²) (V : Finset Sweep.Line)
    (F : Finset (Rule (Option (Fin r)))) (a : Fin r → ℝ) :=
  ∀ l ∈ V, ∀ q ∈ Y, q ∈ l → ∀ x, Other S l q x →
    ∃ b, ∀ H ∈ V, ∀ j ∈ S, j ∈ H → Reads F a x b j

theorem class_reads (hit : ∀ l ∈ V, touches Y l)
    (cl : ∀ l ∈ V, Class B a Y K l) (reg : ∀ l ∈ V, Regular B a l)
    (fix : Fixes B Y a) (d : ScalarList F M) (bn : B.card ≤ M) :
    Common B Y V F a := by
  intro l hl q qY ql x hx
  let i : B := ⟨x,hx.1⟩
  obtain ⟨b,hb⟩ := pins (x := points B) (i := i) (y := a)
    (fun v => (reg _ hl).1 ⟨i,hx.2.1,v⟩)
  refine ⟨b,?_⟩
  intro H hH j hj jH c
  apply d B (by rwa [Fintype.card_coe]) (points B) _ ⟨j,hj⟩ c
  intro u pr fr
  have w : Admits (points B) a u := Admits.drop ⟨pr,fr⟩
  have zp := hb u w (fr i b none rfl)
  have mem : u ∈ K := by
    rw [←cl _ hl q qY ql x hx]
    exact (ker_at_point (p := i)).mpr ⟨w,zp⟩
  obtain ⟨y,hy,yH⟩ := hit H hH
  have zero : u ⟨j,hj⟩ = 0 := by
    by_cases ne : j = y
    · exact fix u w.1 w.2 ⟨j,hj⟩ (ne.symm ▸ hy)
    rw [←cl _ hH y hy yH j ⟨hj,jH,ne⟩] at mem
    exact mem.2 _ rfl
  rw [zero]
  fin_cases c <;> rfl

lemma Common.global (core : Core S T C m L B U) (vs : V ⊆ U) (ys : Y ⊆ S)
    (c : Common B (Y ∩ B) V F a) : Common S Y V F a := by
  intro l hl q qY ql x hx
  have all := (core.all l (vs hl)).2
  obtain ⟨b,t⟩ := c l hl q (mem_inter.mpr ⟨qY,all q (ys qY) ql⟩) ql x
    ⟨all x hx.1 hx.2.1,hx.2⟩
  exact ⟨b,fun H hH j hj jH => t H hH j ((core.all H (vs hH)).2 j hj jH) jH⟩

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.class_reads
#print axioms OrchardRoots.Freeze.Common.global
