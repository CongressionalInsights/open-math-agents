import AngleBudget

/-!
# A fixed finite algebraic rule from preceding observations on the original lines
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C : ℕ}

variable {pivot : Line → ℝ²}

open MvPolynomial

variable {F : Model r} {w : Fin r → ℚ} {x : ℝ² → Line → ℝ}

def arity (C : ℕ) := 624*(140*C)+1
def width (C : ℕ) := 148*C*arity C

lemma long_enough (C : ℕ) (cp : 0 < C) :
    0 < width C ∧ 2*(140*C) ≤ width C := by
  have a : 2 ≤ arity C := by unfold arity;omega
  have b := Nat.mul_le_mul_left (148*C) a
  unfold width
  omega

theorem prediction (C : ℕ) (cp : 0 < C) :
    ∃ (F : Model (arity C)) (w : Fin (arity C) → ℚ) (K : ℕ),
      F ≠ 0 ∧ aeval (fun i => (w i : ℝ)) F ≠ 0 ∧
      ∀ {S : Finset ℝ²} {T : Finset Line} {h : ℝ} {v : Line → ℝ}
        {x : ℝ² → Line → ℝ}, NonCollinearFor 5 (S : Set ℝ²) →
      (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Reading S T x → width C ≤ S.card →
        (∀ p ∈ S, ∀ L, (forecasts T v (width C) x F w p L).card ≤ K) ∧
        C*(missed S T v (width C) x F w).card ≤ S.card^2 := by
  obtain ⟨mp,small⟩ := long_enough C cp
  have big : 624*(140*C) < Fintype.card (Fin (arity C)) := by
    rw [Fintype.card_fin];unfold arity;omega
  obtain ⟨G,g,e⟩ := Balance.core_equation (Fin (arity C)) (width C) (140*C) big
  have uni : Universal (140*C) (width C) G := fun core => e core le_rfl small mp
  obtain ⟨v0,a⟩ := init_ne g
  obtain ⟨D,d⟩ := rule_le G
  refine ⟨G,v0,(width C+1)^arity C*(arity C*D),g,a,?_⟩
  intro S T h v x cap sub o obs size
  constructor
  · intro p hp L
    have q := card_image_le (s := past T v (width C) p L) (f := x p)
    have len := q.trans (past_size o sub hp L (width C))
    exact (d v0 _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right len 1) _))
  have z := count_missed uni a o sub obs cap mp size
  have ce : C*(140*C*arity C*74+70*width C) = 140*C*width C := by unfold width;ring
  have t := Nat.mul_le_mul_left C z
  rw [←mul_assoc C (140*C*arity C*74+70*width C),ce,
    mul_left_comm C (140*C*width C)] at t
  exact Nat.le_of_mul_le_mul_left t (by positivity)

theorem predict_dense (C : ℕ) (cp : 0 < C) :
    ∃ (F : Model (arity (2*C))) (w : Fin (arity (2*C)) → ℚ) (K : ℕ),
      F ≠ 0 ∧ ∀ {S : Finset ℝ²} {T : Finset Line} {h : ℝ} {v : Line → ℝ}
        {x : ℝ² → Line → ℝ}, NonCollinearFor 5 (S : Set ℝ²) →
      (∀ l ∈ T, l ∈ four S) → Ordered S T h v → Reading S T x →
      S.card^2 ≤ C*T.card → width (2*C) ≤ S.card →
        ∃ U ⊆ T, T.card ≤ 2*U.card ∧
        ∀ L ∈ U, ∀ p ∈ S, p ∈ L →
          (forecasts T v (width (2*C)) x F w p L).card ≤ K ∧
            x p L ∈ forecasts T v (width (2*C)) x F w p L := by
  obtain ⟨G,b,K,nz,_,a⟩ := prediction (2*C) (by positivity)
  refine ⟨G,b,K,nz,?_⟩
  intro S T h v x cap sub o obs mass size
  obtain ⟨e,f⟩ := a cap sub o obs size
  let D := missed S T v (width (2*C)) x G b
  have t : 2*D.card ≤ T.card := Nat.le_of_mul_le_mul_left
    (by rw [←mul_assoc,mul_comm C 2]; exact f.trans mass) cp
  refine ⟨T \ D,sdiff_subset,?_,?_⟩
  · have d : D ⊆ T := filter_subset ..
    rw [card_sdiff_of_subset d]
    omega
  intro L l p hp pl
  obtain ⟨m,bad⟩ := mem_sdiff.mp l
  exact ⟨e p hp L,of_not_not (fun q => bad (mem_filter.mpr ⟨m,p,hp,pl,q⟩))⟩

end
end OrchardRoots.History

#print axioms OrchardRoots.History.prediction
#print axioms OrchardRoots.History.predict_dense
