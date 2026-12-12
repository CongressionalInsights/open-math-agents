import RemoteLabels

/-!
# Each label is the intersection of two original lines with locally recoverable endpoints
-/

namespace OrchardRoots.Recover
open Finset Motion Balance Freeze Shift Track
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four Core)

variable {S B Y W A Z : Finset ℝ²} {T U V : Finset Sweep.Line} {l k : Sweep.Line}
  {C m M r h : ℕ} {D : Tests (Fin r)} {a : Fin r → ℝ} {p x z : ℝ²} {g : ℝ² → ℝ²}

variable {t : Fin 4 → ℝ²} {i : Fin 4}

def scale (C : ℕ) := 140*(32*C*C)

def Joint (T : Finset Sweep.Line) (t : Fin 4 → ℝ²) (p : ℝ²) : Prop :=
  t 0 ≠ t 1 ∧ t 2 ≠ t 3 ∧
    line[ℝ,t 0,t 1] ∈ T ∧ line[ℝ,t 2,t 3] ∈ T ∧
    line[ℝ,t 0,t 1] ≠ line[ℝ,t 2,t 3] ∧
    p ∈ line[ℝ,t 0,t 1] ∧ p ∈ line[ℝ,t 2,t 3]

lemma clear_pencil (sub : ∀ l ∈ T, l ∈ four S) (busy : Busy S T C) (ps : p ∈ S)
    (low : 4*C ≤ S.card) (small : 2*C*Z.card ≤ S.card) (cp : 0 < C) :
    ∃ t : Fin 4 → ℝ², Joint T t p ∧ ∀ i, t i ∈ S ∧ t i ≠ p ∧ t i ∉ Z := by
  let H := T.filter (Sweep.free (Z.erase p))
  have big : 1 < (star H p).card := by
    have loss := (busy _ ps).trans (Nat.mul_le_mul_left _
      ((Sweep.lost_at sub (notMem_erase p Z)).trans
        (Nat.add_le_add_left (card_erase_le ..) _)))
    change S.card ≤ C*((star H p).card + Z.card) at loss
    by_contra! r
    nlinarith only [low,small,cp,loss,Nat.mul_le_mul_left C r]
  obtain ⟨l,hl,k,hk,d⟩ := one_lt_card.mp big
  have get (j) (hj : j ∈ star H p) :
      ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ line[ℝ,x,z] = j ∧ j ∈ T ∧ p ∈ j ∧
        (x ≠ p ∧ x ∉ Z) ∧ (z ≠ p ∧ z ∉ Z) := by
    obtain ⟨e,o⟩ := mem_filter.mp hj
    obtain ⟨u,f⟩ := mem_filter.mp e
    obtain ⟨x,xs,xl,xp,_⟩ := third_point (sub _ u) p p
    obtain ⟨z,zs,zl,zp,zx⟩ := third_point (sub _ u) p x
    exact ⟨x,xs,z,zs,zx.symm,line_through (sub _ u) xl zl zx.symm,u,o,
      ⟨xp,fun m => f _ (mem_erase.mpr ⟨xp,m⟩) xl⟩,zp,fun m => f _ (mem_erase.mpr ⟨zp,m⟩) zl⟩
  obtain ⟨a,sa,b,sb,ab,e,t1,p1,m1,m2⟩ := get _ hl
  obtain ⟨c,sc,d',sd,cd,f,t2,p2,m3,m4⟩ := get _ hk
  refine ⟨![a,b,c,d'],?_,?_⟩
  · change a ≠ b ∧ c ≠ d' ∧ line[ℝ,a,b] ∈ T ∧ line[ℝ,c,d'] ∈ T ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d'] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d']
    rw [e,f]
    exact ⟨ab,cd,t1,t2,d,p1,p2⟩
  intro i
  fin_cases i
  · exact ⟨sa,m1⟩
  · exact ⟨sb,m2⟩
  · exact ⟨sc,m3⟩
  exact ⟨sd,m4⟩

lemma clear_joint (sub : ∀ l ∈ T, l ∈ four S) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (busy : Busy S T C) (cp : 0 < C) (w : 4*C*W.card ≤ S.card)
    (low : 4*C ≤ S.card) (mp : 0 < m) (mn : m ≤ S.card) (ps : p ∈ S) :
    ∃ t, Joint T t p ∧ ∀ i, t i ≠ p ∧ Patch S S (T.filter (Sweep.free W)) (scale C) m (t i) := by
  let R := remote S W T (scale C) m
  have f : 4*C*R.card < S.card := few_remote sub cap busy cp (by nlinarith only [w]) mp mn
  have small : 2*C*(W ∪ R).card ≤ S.card := by
    apply le_trans (Nat.mul_le_mul_left _ (card_union_le ..))
    nlinarith only [f,w]
  obtain ⟨t,j,good⟩ := clear_pencil sub busy ps low small cp
  refine ⟨t,j,?_⟩
  intro i
  obtain ⟨xs,d,e⟩ := good i
  refine ⟨d,?_⟩
  by_contra no
  exact e (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨xs,fun a => e (mem_union_left _ a)⟩,no⟩))

lemma Joint.fixed (j : Joint T t p) (sub : ∀ l ∈ T, l ∈ four S)
    (f : Faithful B g) (pb : p ∈ B) (tb : ∀ i, t i ∈ B) (fix : ∀ i, g (t i) = t i) :
    g p = p := by
  obtain ⟨a,b,u,v,d,c,e⟩ := j
  have x := (f.line_iff _ (tb 0) _ (tb 1) a _ pb).mpr c
  have z := (f.line_iff _ (tb 2) _ (tb 3) b _ pb).mpr e
  rw [fix,fix] at x z
  by_contra ne
  exact d ((line_through (sub _ u) x c ne).symm.trans (line_through (sub _ v) z e ne))

end
end OrchardRoots.Recover

#print axioms OrchardRoots.Recover.clear_joint
#print axioms OrchardRoots.Recover.Joint.fixed
