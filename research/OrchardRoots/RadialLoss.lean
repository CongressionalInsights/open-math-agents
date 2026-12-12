import RankExceptions

/-!
# At most one exceptional carrier per endpoint once its motion has rank at most one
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

def Radial (B : Finset ℝ²) (a : Fin r → ℝ) (p : B) (L : Sweep.Line) :=
  (p:ℝ²) ∈ L ∧ ∃ u, Admits (points B) a u ∧ u p ≠ 0 ∧
    ∃ q s : ℝ², q ∈ L ∧ s ∈ L ∧ q ≠ s ∧ (p:ℝ²) ≠ q ∧ wedge (u p) (chart q - chart s) = 0

lemma single_ray (l : L ∈ four B) (h : H ∈ four B) (low : ¬ Wide B a L)
    (e : Radial B a p L) (f : Radial B a p H) : L = H := by
  obtain ⟨pl,u,g,nu,q,s,ql,sl,qs,_,zero⟩ := e
  obtain ⟨ph,v,t,nv,y,z,yh,zh,yz,py,e⟩ := f
  by_contra neq
  have ne : wedge (chart q-chart s) (chart y-chart z) ≠ 0 := by
    have b := directions l h neq pl ph ql sl yh zh qs yz py
    simp only [area,normal,wedge,Prod.fst_sub,Prod.snd_sub] at b ⊢
    intro w
    apply b
    linear_combination w
  have uv : wedge (v p) (u p) = 0 := by
    by_contra nonzero
    exact low ⟨p,pl,span_pair t g nonzero⟩
  have second : wedge (u p) (chart y-chart z) = 0 := by
    by_contra n
    exact nv (Fixed.independent n uv e)
  exact nu (Fixed.independent ne zero second)

def TangentLoss (B : Finset ℝ²) (a : Fin r → ℝ) (L : Sweep.Line) :=
  ¬Wide B a L ∧ ∃ p : B, Radial B a p L

lemma radial_loss (sub : ∀ l ∈ U, l ∈ four B) (a : Fin r → ℝ) :
    (U.filter (TangentLoss B a)).card ≤ B.card := by
  let V := U.filter (TangentLoss B a)
  have pick (l) (hl : l ∈ V) : ∃ p : B, Radial B a p l := (mem_filter.mp hl).2.2
  rcases V.eq_empty_or_nonempty with v|v
  · change V.card ≤ _
    rw [v,card_empty]
    exact Nat.zero_le _
  obtain ⟨l,hl⟩ := v
  obtain ⟨p,_⟩ := pick l hl
  have : Nonempty ↥B := ⟨p⟩
  choose! f h using pick
  refine (card_le_card_of_injOn f (t := univ) (fun _ _ => mem_univ _) ?_).trans_eq (by simp)
  intro j hj k hk s
  exact single_ray (sub _ (mem_filter.mp hj).1) (sub _ (mem_filter.mp hk).1)
    (mem_filter.mp hj).2.1 (h _ hj) (s.symm ▸ h _ hk)

end
end OrchardRoots.Freeze

#print axioms OrchardRoots.Freeze.single_ray
#print axioms OrchardRoots.Freeze.radial_loss
