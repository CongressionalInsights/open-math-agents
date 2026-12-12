import RadialLoss
import PivotBlocks

/-!
# Fixing one nonpivot mark fixes every mark on this line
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
variable {q j : ↥B} {u : B → P}

def Regular (B : Finset ℝ²) (a : Fin r → ℝ) (L : Sweep.Line) :=
  ¬Wide B a L ∧ ¬TangentLoss B a L

lemma transfer (l : L ∈ four B) (good : Regular B a L)
    (pL : (p:ℝ²) ∈ L) (qL : (q:ℝ²) ∈ L) (pq : p ≠ q)
    (g : Admits (points B) a u) (z : u p = 0) (y : u q = 0)
    (jL : (j:ℝ²) ∈ L) : u j = 0 := by
  have ne : (p:ℝ²) ≠ (q:ℝ²) := fun e => pq (Subtype.ext e)
  by_contra n
  have jp : (j:ℝ²) ≠ (p:ℝ²) := fun e => n (by rw [Subtype.ext e,z])
  refine good.2 ⟨good.1,j,jL,u,g,n,p,q,pL,qL,ne,jp,?_⟩
  have e := g.1 j p q (det_zero l jL pL qL ne)
  rw [z,y] at e
  change wedge (u j) (points B p - points B q) = 0
  simp only [tangent,rate,wedge,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at e ⊢
  linear_combination e

def extend (a : Fin r → ℝ) (t : ℝ) : Option (Fin r) → ℝ
  | some i => a i
  | none => t

lemma Admits.drop {I : Type} {x : I → P} {v : I → P} {t : ℝ}
    (b : Admits x (extend a t) v) : Admits x a v :=
  ⟨b.1,fun i h j e => b.2 i h (some j) e⟩

lemma one_input (l : L ∈ four B) (good : Regular B a L)
    (fix : Fixes B Y a) (yq : (q:ℝ²) ∈ Y)
    (pL : (p:ℝ²) ∈ L) (qL : (q:ℝ²) ∈ L) (pq : p ≠ q) :
    ∃ b, ∀ j : B, (j:ℝ²) ∈ L → ∀ c, Locked (points B)
      (extend a (atPt (points B p) b)) j c := by
  obtain ⟨b,hit⟩ := pins (x := points B) (i := p) (y := a) (fun h => good.1 ⟨p,pL,h⟩)
  refine ⟨b,?_⟩
  intro j jl c u pr fr
  have w : Admits (points B) a u := Admits.drop ⟨pr,fr⟩
  have zp := hit u w (fr p b none rfl)
  have zq := fix u pr w.2 q yq
  rw [transfer l good pL qL pq w zp zq jl]
  fin_cases c <;> rfl

def Reads (D : Finset (Rule (Option (Fin r)))) (a : Fin r → ℝ)
    (p : ℝ²) (b : Fin 2) (q : ℝ²) :=
  contains D (extend a (atPt (chart p) b)) (chart q)

theorem on_record {F : Finset (Rule (Option (Fin r)))}
    (d : ScalarList F M) (bn : B.card ≤ M)
    (l : L ∈ four B) (good : Regular B a L)
    (fix : Fixes B Y a) {y x : ℝ²} (yb : y ∈ B) (yY : y ∈ Y) (yl : y ∈ L)
    (xb : x ∈ B) (xl : x ∈ L) (xy : x ≠ y) :
    ∃ b, ∀ z ∈ B, z ∈ L → Reads F a x b z := by
  obtain ⟨b,h⟩ := one_input l good fix (q := ⟨y,yb⟩) (p := ⟨x,xb⟩)
    yY xl yl (fun e => xy (congrArg Subtype.val e))
  refine ⟨b,?_⟩
  intro z zb zl c
  exact d B (by rwa [Fintype.card_coe]) (points B) _ ⟨z,zb⟩ c (h ⟨z,zb⟩ zl c)

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.transfer
#print axioms OrchardRoots.Freeze.one_input
#print axioms OrchardRoots.Freeze.on_record
