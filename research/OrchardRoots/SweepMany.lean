import SweepCore

/-!
# The same original records survive at most prescribed scales
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

variable {P I : Type} {A : Finset P} {T : Finset I} {H : I → Finset P}
  {k C m h : ℕ} {M : Finset ℕ}

/-- The loss parameter controls both the fraction of omitted records and
the fraction of omitted scales on each surviving record. -/
def charge (k C h : ℕ) := 5*(3*k+2)*C*h^2

def missed (A : Finset P) (T : Finset I) (H : I → Finset P)
    (k R : ℕ) (M : Finset ℕ) (x : I) : Finset ℕ :=
  M.filter fun m => ¬patch A T H k m R x

lemma budgeted (V : Cover A T H k m) (cp : 0 < C) (h : ℕ) (mass : A.card^2 ≤ C*T.card) :
    h^2*(T.filter fun a => ¬patch A T H k m (charge k C h) a).card ≤ T.card := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5*(3*k+2)*C)
  rw [← mul_assoc]
  exact (loss V (charge k C h)).trans ((Nat.mul_le_mul_left _ mass).trans_eq
    (mul_assoc ..).symm)

theorem many_scales (all : ∀ m ∈ M, Nonempty (Cover A T H k m))
    (cp : 0 < C) (h : ℕ) (mass : A.card^2 ≤ C*T.card) (ne : M.Nonempty) :
    ∃ U ⊆ T, h*(T.card-U.card) ≤ T.card ∧
      ∀ a ∈ U, h*(missed A T H k (charge k C h) M a).card ≤ M.card := by
  let R := charge k C h
  let w := missed A T H k R M
  let U := T.filter (fun a => h*(w a).card ≤ M.card)
  let W := T.filter (fun a => ¬h*(w a).card ≤ M.card)
  have e : U.card + W.card = T.card := card_filter_add_card_filter_not ..
  refine ⟨U,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have count : (∑ a ∈ T, (w a).card) =
      (∑ m ∈ M, (T.filter fun a => ¬patch A T H k m R a).card) := by
    calc
      _ = ∑ a ∈ T, ∑ m ∈ M, (if ¬patch A T H k m R a then (1:ℕ) else 0) := by
        simp only [w,missed,← sum_filter, sum_const, smul_eq_mul,mul_one]
      _ = _ := by rw [sum_comm]; simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have high (a : I) (hx : a ∈ W) : M.card ≤ h*(w a).card :=
    le_of_not_ge (mem_filter.mp hx).2
  have s : W.card*M.card ≤ h*∑ a ∈ T, (w a).card := by
    have sm := sum_le_sum high
    rw [sum_const,smul_eq_mul,← mul_sum] at sm
    exact sm.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset ..)))
  rw [show T.card - U.card = W.card by omega]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  calc
    _ = h*(W.card*M.card) := mul_assoc ..
    _ ≤ h*(h*∑ a ∈ T, (w a).card) := Nat.mul_le_mul_left _ s
    _ = ∑ m ∈ M, h^2*(T.filter fun a => ¬patch A T H k m R a).card := by
      rw [count,← mul_assoc,←sq,mul_sum]
    _ ≤ ∑ _m ∈ M, T.card :=
      sum_le_sum (fun m hm => budgeted (all m hm).some cp h mass)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.many_scales
