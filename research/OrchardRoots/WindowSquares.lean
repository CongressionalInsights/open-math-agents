import FiniteSquares

/-!
# The two exclusion budgets in a family of order d squared
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}
variable {u v : ι × ι} {E F : Finset (ι × ι)} {p : Order4} {A : Finset α}

theorem window_squares (H : ℕ) (hp : 0 < H) :
    ∃ L : ℕ, 0 < L ∧ ∀ {α ι : Type} {A : Finset α} {T : Finset ι}
        {f : ι → Fin 4 → α} {E F : Finset (ι × ι)} {D : ℕ}, 0 < D →
      Unique T f → (∀ r ∈ T, ∀ i, f r i ∈ A) → A.card ≤ H*D → D^2 ≤ H*T.card →
      (∀ r ∈ T, L*(T.filter fun s => (r,s) ∈ E).card ≤ D^2) →
      (∀ r ∈ T, L*(T.filter fun s => (r,s) ∈ F).card ≤ D) →
      ∃ r ∈ T, D^2 ≤ L*(T.filter fun s => (r,s) ∈ kept T f E F).card := by
  obtain ⟨K,kp,w⟩ := finite_squares (H^3) (by positivity)
  let R := 1024*K
  let L := R*H*H
  refine ⟨L,by unfold L R;positivity,?_⟩
  intro α ι A T f E F D dp g b sz mass oe af
  have m : T.card^2 ≤ K*(squares T f).card := by
    refine w g b ((Nat.pow_le_pow_left sz 2).trans ?_)
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (H^2) mass).trans_eq (by ring)
  have non : T.Nonempty := by
    apply card_pos.mp
    exact Nat.pos_of_ne_zero fun z => (by rw [z,mul_zero] at mass
                                          exact (by positivity : 0 < D^2).not_ge mass)
  have e : R*(within T E).card ≤ T.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ = R*H*(within T E).card := by ring
      _ ≤ L*(within T E).card := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hp)
      _ ≤ T.card*D^2 := window_budget T E L _ oe
      _ ≤ _ := (Nat.mul_le_mul_left _ mass).trans_eq (by ring)
  have a : R*((within T F).card*A.card) ≤ T.card^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ H*(R*((within T F).card*(H*D))) := by gcongr
      _ = L*(within T F).card*D := by unfold L;ring
      _ ≤ T.card*D*D := Nat.mul_le_mul_right _ (window_budget T F L _ af)
      _ = T.card*D^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ mass).trans_eq (by ring)
  obtain ⟨r,i,h⟩ := good_row g b m e a non
  refine ⟨r,i,mass.trans ((Nat.mul_le_mul_left H h).trans ?_)⟩
  rw [←mul_assoc,mul_comm H]
  have p : 2*K ≤ R := by unfold R;omega
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ p).trans (Nat.le_mul_of_pos_right _ hp))

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.window_squares
