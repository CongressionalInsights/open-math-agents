import GlobalMask

/-!
# All but one mark generally have many supporting original lines, despite deletions
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

open MvPolynomial
variable {F : Model r} {w : Fin r → ℚ} {c d : Line → Bool} {a : Finset ℝ²}

def Ample (C m : ℕ) (F : Model r) (w : Fin r → ℚ) :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Line} {v : Line → ℝ} {h : ℝ},
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ l ∈ T, l ∈ four S) → Ordered S T h v →
    C*(shortage S T v m (5*C) B F w).card ≤ S.card^2

lemma ample_of_resilient (g : Resilient (5*C) m F w) : Ample C m F w := by
  intro B
  obtain ⟨N,n⟩ := g B
  refine ⟨N,?_⟩
  intro S T v h size cap sub o
  let D := shortage S T v m (5*C) B F w
  let P := deficient S T v m (5*C) B F w
  obtain ⟨y,x,z,s,xy⟩ := choose_trio (P := P) (D := D) sub (filter_subset ..)
    (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨E,H,b,k,t,hit⟩ := mask S T v m (5*C) B F w
  let Z (i : Bool × Bool) :=
    doubleLoss T v m E y x z (fun _ => i.1) (fun _ => i.2) F w
  have small (i) (_ : i ∈ univ) : 5*C*(Z i).card ≤ S.card^2 := n size cap s o k _ _
  have cover : D ⊆ H ∪ univ.biUnion Z := by
    intro L hl
    obtain ⟨l,_⟩ := mem_filter.mp hl
    obtain ⟨a,d⟩ := xy L hl
    by_cases e : L ∈ H
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_biUnion.mpr ⟨(b (x L),b (z L)),mem_univ _,mem_filter.mpr
      ⟨l,fun u => e (hit s.pivot s.first s.xy L l a u),fun u => e (hit s.pivot s.last s.zy L l d u)⟩⟩)
  have le := (card_le_card cover).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have bound : 5*C*D.card ≤ S.card^2 + 4*S.card^2 := by
    apply (Nat.mul_le_mul_left (5*C) le).trans
    rw [mul_add,mul_sum]
    exact Nat.add_le_add t ((sum_le_sum small).trans_eq (by simp [smul_eq_mul]))
  rw [mul_assoc] at bound
  change C*D.card ≤ S.card^2
  omega

theorem abundant (C : ℕ) (cp : 0 < C) :
    ∃ (m : ℕ) (F : Model (arity (2*(5*C)))) (w : Fin (arity (2*(5*C))) → ℚ),
      0 < m ∧ F ≠ 0 ∧ aeval (fun i => (w i : ℝ)) F ≠ 0 ∧ Ample C m F w := by
  obtain ⟨m,G,b,mp,gn,t,g⟩ := resilient_rule (5*C) (by positivity)
  exact ⟨m,G,b,mp,gn,t,ample_of_resilient g⟩

lemma three_ready (sub : ∀ l ∈ T, l ∈ four S)
    (l : L ∈ T) (ok : L ∉ shortage S T v m C B F w) :
    3 ≤ (S.filter fun q => q ∈ L ∧ Ready S T v m C B F w q).card := by
  let P := deficient S T v m C B F w
  have a : (P.filter fun q => q ∈ L).card ≤ 1 :=
    le_of_not_gt (fun b => ok (mem_filter.mpr ⟨l,b⟩))
  have g : S.filter (fun q => q ∈ L) ⊆ (P.filter fun q => q ∈ L) ∪
      (S.filter fun q => q ∈ L ∧ Ready S T v m C B F w q) := by
    intro q h
    obtain ⟨b,e⟩ := mem_filter.mp h
    by_cases f : Ready S T v m C B F w q
    · exact mem_union_right _ (mem_filter.mpr ⟨b,e,f⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨b,f⟩,e⟩)
  have s := (card_le_card g).trans (card_union_le ..)
  rw [four_points (sub _ l)] at s
  omega

end
end OrchardRoots.History

#print axioms OrchardRoots.History.abundant
#print axioms OrchardRoots.History.three_ready
