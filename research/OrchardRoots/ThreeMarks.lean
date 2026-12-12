import DisjointRoutes

/-!
# Three marks per line have simultaneous disjoint recovery, with one fixed formula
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

def demand (r J : ℕ) := J+J+4*r*J

def productive (S : Finset ℝ²) (T : Finset Line) (v : Line → ℝ) (m C J : ℕ)
    (F : Model r) (w : Fin r → ℚ) :=
  S.filter fun q => Ready S T v m (5*C) (demand r J) F w q

theorem simultaneous (C : ℕ) (cp : 0 < C) :
    ∃ (m : ℕ) (F : Model (arity (2*(5*C)))) (w : Fin (arity (2*(5*C))) → ℚ),
      0 < m ∧ F ≠ 0 ∧ aeval (fun i => (w i : ℝ)) F ≠ 0 ∧
      ∀ J : ℕ, ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Line} {v : Line → ℝ} {h : ℝ},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → (∀ l ∈ T, l ∈ four S) → Ordered S T h v →
      let A := productive S T v m C J F w
      (∃ U ⊆ T, C*(T \ U).card ≤ S.card^2 ∧
        ∀ L ∈ U, 3 ≤ (A.filter fun p => p ∈ L).card) ∧
      ∀ {I : Type} (D : Finset I) (q : I → ℝ²) (b : I → Bool) (avoid : Finset ℝ²),
      D.card ≤ J → avoid.card ≤ J → (∀ i ∈ D, q i ∈ A) →
        ∃ e, Selected S T v m F w D (avoid ∪ D.image q) q b e := by
  obtain ⟨m,G,w,mp,ng,nz,g⟩ := abundant C cp
  refine ⟨m,G,w,mp,ng,nz,?_⟩
  intro J
  let B := demand (arity (2*(5*C))) J
  obtain ⟨N,u⟩ := g B
  refine ⟨max N (5*C*B+1),?_⟩
  intro S T v h n cap sub o A
  constructor
  · let D := shortage S T v m (5*C) B G w
    have small : C*D.card ≤ S.card^2 := u ((le_max_left ..).trans n) cap sub o
    refine ⟨T \ D,sdiff_subset,?_,?_⟩
    · refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans small
      intro i hi
      obtain ⟨l,r⟩ := mem_sdiff.mp hi
      exact of_not_not fun h => r (mem_sdiff.mpr ⟨l,h⟩)
    intro L l
    obtain ⟨t,k⟩ := mem_sdiff.mp l
    refine (three_ready sub t k).trans (card_le_card ?_)
    intro p hp
    obtain ⟨c,d,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨c,e⟩,d⟩
  intro I D q b avoid jd ja ok
  have big : 5*C*B < S.card := (le_max_right ..).trans n
  refine choose_disjoint sub q b big _ ?_ (fun i hi => (mem_filter.mp (ok i hi)).2)
  exact Nat.add_le_add ((card_union_le ..).trans
    (Nat.add_le_add ja (card_image_le.trans jd))) (Nat.mul_le_mul_left _ jd)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.simultaneous
