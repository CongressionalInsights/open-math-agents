import SharedInput
import TrimRegular

/-!
# Almost all original lines belong to a dense block with common scalar decoding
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

def Group (S Y : Finset ℝ²) (T : Finset Sweep.Line) (F : Finset (Rule (Option (Fin r))))
    (C m : ℕ) (l : Sweep.Line) :=
  ∃ a : Fin r → ℝ, From Y a ∧ ∃ V ⊆ T, l ∈ V ∧ m^2 ≤ (26*C)^2*V.card ∧
    (∀ j ∈ V, touches Y j) ∧ Common S Y V F a

lemma Group.larger (g : Group S Y V F C m L) (s : V ⊆ T) :
    Group S Y T F C m L := by
  obtain ⟨a,f,W,w,t,b,h,k⟩ := g
  exact ⟨a,f,W,w.trans s,t,b,h,k⟩

lemma group_of_core (core : Core S T C m L B U) (ys : Y ⊆ S)
    (hit : ∀ l ∈ T, touches Y l)
    {F : Finset (Rule (Option (Fin (624*C))))}
    (derive : ∀ Z ⊆ B, (∀ l ∈ U, touches Z l) →
      ∃ a : Fin (624*C) → ℝ, From Z a ∧ Fixes B Z a ∧
        ∃ W ⊆ U, m^2 ≤ 2*C*W.card ∧ ∀ l ∈ W, Regular B a l)
    (d : ScalarList F M) (bn : B.card ≤ M) (mp : 0 < m) :
    ∃ l ∈ T, Group S Y T F C m l := by
  let Z := Y ∩ B
  have h (l) (hl : l ∈ U) : touches Z l := by
    obtain ⟨q,hq,f⟩ := hit l (core.sub hl)
    exact ⟨q,mem_inter.mpr ⟨hq,(core.all l hl).2 q (ys hq) f⟩,f⟩
  obtain ⟨a,f,fix,W,ws,w,reg⟩ := derive Z inter_subset_right h
  obtain ⟨K,V,vs,b,c⟩ := cluster (U := W) (fun l hl => (core.all l (ws hl)).1)
    inter_subset_right (fun l hl => h l (ws hl)) fix reg core.size mp w
  have vu := vs.trans ws
  have g := class_reads (fun l hl => h l (vu hl)) c (fun l hl => reg l (vs hl)) fix d bn
  obtain ⟨l,hl⟩ := dense_nonempty mp b
  have vt := vu.trans core.sub
  refine ⟨l,vt hl,a,?_,V,vt,hl,b,fun j e => hit _ (vt e),g.global core vu ys⟩
  intro i
  obtain ⟨q,hq,s,e⟩ := f i
  exact ⟨q,(mem_inter.mp hq).1,s,e⟩

def unread (S Y : Finset ℝ²) (T : Finset Sweep.Line)
    (F : Finset (Rule (Option (Fin (arity C))))) (m : ℕ) :=
  T.filter fun l => touches Y l ∧ ¬ Group S Y T F (140*C) m l

/-- The arity of the auxiliary inputs is independent of the scale.
The size of the output list may depend on the maximum scale M. -/
theorem reading_blocks (C : ℕ) (cp : 0 < C) :
    ∃ m₀ : ℕ, ∀ M ≥ m₀, ∃ F : Finset (Rule (Option (Fin (arity C)))),
      (∀ y (A : Finset P), (∀ p ∈ A, contains F y p) → A.card ≤ (degree F)^2) ∧
      ∀ {S Y : Finset ℝ²} {T : Finset Sweep.Line} {m : ℕ},
      m₀ ≤ m → m ≤ M → m ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      Y ⊆ S → (∀ l ∈ T, l ∈ four S) → C*(unread S Y T F m).card < S.card^2 := by
  obtain ⟨n,get⟩ := regular_core (140*C) (by positivity)
  refine ⟨n+1,?_⟩
  intro M _
  obtain ⟨F,d⟩ := scalar_list (Option (Fin (arity C))) (13*M)
  refine ⟨F,few_points F,?_⟩
  intro S Y T m big size mn cap ys sub
  by_contra! mass
  let W := unread S Y T F m
  have wt : W ⊆ T := filter_subset ..
  have mp : 0 < m := by omega
  obtain ⟨L,B,U,core⟩ := dense_patch cap (T := W) (fun _ h => sub _ (wt h)) cp mass mp mn
  have hit (l) (h : l ∈ W) := (mem_filter.mp h).2.1
  obtain ⟨l,h,b⟩ := group_of_core core ys hit
    (fun _ zb t => get m (by omega) core cap zb t) d
    (core.size.trans (Nat.mul_le_mul_left _ size)) mp
  exact (mem_filter.mp h).2.2 (b.larger wt)

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.group_of_core
#print axioms OrchardRoots.Freeze.reading_blocks
