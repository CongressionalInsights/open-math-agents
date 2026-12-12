import AllRounds

/-!
# Any positive proportion of the points determines a uniform list on a dense subconfiguration
-/

namespace OrchardRoots.Broad
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open Track (Busy supports star dense_restriction)
open Freeze (touches)
open Shift (Tests)
open Recover (Works length)
open Gap (step cost)

variable {S B Y Z W A : Finset ℝ²} {T U V N : Finset Line}
  {l k : Line} {p q : ℝ²} {m n i L R C H : ℕ}
variable {t r : ℕ} {D : Tests (Fin (length L))}


def Spans (R H t : ℕ) (D : Tests (Fin (length (rounds R H)))) : Prop :=
  ∀ {S B : Finset ℝ²} {T U : Finset Line} {m : ℕ}, Piece S T m R B U →
    NonCollinearFor 5 (S : Set ℝ²) → t ≤ m →
    ∀ Y ⊆ B, B.card ≤ H*Y.card → B ⊆ run D (rounds R H) Y

theorem spans (R H : ℕ) (rp : 0 < R) (hp : 0 < H) :
    ∃ t : ℕ, 0 < t ∧ ∃ D : Tests (Fin (length (rounds R H))), Spans R H t D := by
  let L := rounds R H
  have l : 2*R ≤ L := rounds_ge rp hp
  have lp : 0 < L := by omega
  obtain ⟨s,_,D,reg,_⟩ := Recover.works L lp
  refine ⟨R*(L*s)+1, by omega,D,?_⟩
  intro S B T U m u cap large Y y lo
  have sz : L*s ≤ B.card := Nat.le_of_mul_le_mul_left
    ((Nat.le_of_succ_le large).trans u.large) rp
  exact recover_all reg lp sz u (cap.subset u.subset) rfl l y lo

/-- The retained set and line family are chosen before any inputs.
There is no hitting or distribution condition on the inputs beyond their size. -/
theorem positive_inputs (C H : ℕ) (cp : 0 < C) (hp : 0 < H) :
    let L := rounds (2*C) H
    ∃ t : ℕ, 0 < t ∧ ∃ D : Tests (Fin (length L)),
      ∀ {S : Finset ℝ²} {T : Finset Line}, t ≤ S.card →
        NonCollinearFor 5 (S : Set ℝ²) → (∀ l ∈ T, l ∈ four S) → S.card^2 ≤ C*T.card →
        ∃ B ⊆ S, ∃ U ⊆ T, supports S B U ∧ S.card ≤ 2*C*B.card ∧
          B.card^2 + S.card*B.card ≤ 2*C*U.card ∧
          ∀ Y ⊆ B, B.card ≤ H*Y.card → B ⊆ run D L Y ∧
            (run D L Y).card ≤ (cost D)^[L] Y.card := by
  obtain ⟨t,tp,D,w⟩ := spans (2*C) H (by positivity) hp
  refine ⟨t,tp,D,?_⟩
  intro S T large cap sub mass
  have m : bill S.card S ≤ 2*C*T.card := by
    rw [bill,mul_assoc,←sq,two_mul]
    exact Nat.add_le_add mass mass
  obtain ⟨B,U,u⟩ := select_piece sub (card_pos.mp (tp.trans_le large)) m
  exact ⟨B,u.subset,U,u.sub,u.all,u.large,by rw [add_comm]; exact u.mass,
    fun Y y lo => ⟨w u cap large Y y lo,run_cost _ _ le_rfl⟩⟩

end
end OrchardRoots.Broad

#print axioms OrchardRoots.Broad.spans
#print axioms OrchardRoots.Broad.positive_inputs
