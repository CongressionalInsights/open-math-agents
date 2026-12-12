import TwoFailures

/-!
# One bounded algebraic rule for every linear budget of forbidden pairs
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

def Resilient (C m : ℕ) (F : Model r) (w : Fin r → ℚ) :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Line} {y x z : Line → ℝ²}
    {E : Finset (ℝ² × ℝ²)} {v : Line → ℝ} {h : ℝ},
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Trio S T y x z → Ordered S T h v →
    E.card ≤ B*S.card → ∀ c d : Line → Bool,
      C*(doubleLoss T v m E y x z c d F w).card ≤ S.card^2

lemma halves {D H : Finset Line} {n : ℕ} (a : 2*C*(D \ H).card ≤ n) (b : 2*C*H.card ≤ n) :
    C*D.card ≤ n := by
  have u : D ⊆ (D \ H) ∪ H := fun i h => by
    by_cases l : i ∈ H
    · exact mem_union_right _ l
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,l⟩)
  have p := Nat.mul_le_mul_left (2*C) ((card_le_card u).trans (card_union_le ..))
  rw [mul_add] at p
  rw [mul_assoc] at a b
  rw [mul_assoc,mul_assoc,mul_assoc] at p
  omega

theorem resilient_rule (C : ℕ) (cp : 0 < C) :
    ∃ (m : ℕ) (F : Model (arity (2*C))) (w : Fin (arity (2*C)) → ℚ),
      0 < m ∧ F ≠ 0 ∧ aeval (fun i => (w i : ℝ)) F ≠ 0 ∧ Resilient C m F w := by
  let J := 2*C
  let R := 140*J
  have jp : 0 < J := by unfold J;positivity
  obtain ⟨k,kp,tr⟩ := threshold (arity J)
  let m := 148*J*k
  have mp : 0 < m := by unfold m;positivity
  have larg : 2*R ≤ m := by
    have t := Nat.mul_le_mul_left (148*J) kp
    unfold m R
    omega
  have big : 624*R < Fintype.card (Fin (arity J)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨G,g,e⟩ := Balance.core_equation (Fin (arity J)) m R big
  have u : Universal R m G := fun core => e core le_rfl larg mp
  obtain ⟨w,nz⟩ := init_ne g
  refine ⟨m,G,w,mp,g,nz,?_⟩
  intro B
  obtain ⟨N,few⟩ := few_foci J B m jp
  refine ⟨max m N,?_⟩
  intro S T y x z E v h n cap p o b c d
  refine halves ?_ (few ((le_max_right ..).trans n) cap p o b)
  have z := double_budget o p cap mp ((le_max_left ..).trans n) u nz tr E c d
  have ce : J*(R*k*74+70*m) = R*m := by unfold m R;ring
  have t := Nat.mul_le_mul_left J z
  rw [←mul_assoc J (R*k*74+70*m),ce,mul_left_comm J (R*m)] at t
  exact Nat.le_of_mul_le_mul_left t (by unfold R;positivity)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.resilient_rule
