import LocalSlots

/-!
# A dense set of nearby events has a dense block on few labels
-/

namespace OrchardRoots.Band
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Wires)
variable {α : Type} {A B F P Q R S T U V X Y Z : Finset α}
  {a b p q z : α} {k m n d D : ℕ} {𝓕 : Finset (Finset α)}
  {f : Wires α} {s t w r ρ : ℝ} {x y u : ℝ²}

open Zone (Cap Nested Covers)
open Zone.Wires
variable {I : Finset ℝ} {J L : Finset (α × α)}

open Belt (region dist triangle)
variable {i j l c h v : ℕ} {σ τ : ℝ}
variable {B₀ H : Finset ℕ}

variable {β : Type} {T₀ : Finset β} {x₀ : β → α} {v₀ : β → ℝ}


def block (f : Wires α) (A : Finset α) (T : Finset β)
    (x : β → α) (v : β → ℝ) (i m l : ℕ) :=
  T.filter fun e => Fits f A i m (v e) (x e) ∧ slot f A i m (v e) = l

lemma copies (f : Wires α) (A : Finset α) (v : β → ℝ) (x : β → α)
    (T : Finset β) (m : ℕ) :
    T.card*m ≤ ∑ i ∈ ranks A m, (T.filter fun e => Fits f A i m (v e) (x e)).card := by
  let R := fun e i => Fits f A i m (v e) (x e)
  have rev : ∑ e ∈ T, ((ranks A m).filter (R e)).card =
      ∑ i ∈ ranks A m, (T.filter fun e => Fits f A i m (v e) (x e)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  rw [←rev,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun e _ => ?_
  let h := (above f A (v e) (x e)).card
  have sz : h ≤ A.card := card_filter_le ..
  have sub : Ioc h (h+m) ⊆ (ranks A m).filter (R e) := by
    intro i a
    obtain ⟨j,w⟩ := mem_Ioc.mp a
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),j,w⟩
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using card_le_card sub

lemma each_block (e : ∀ b ∈ T₀, x₀ b ∈ A) (a : ∀ b ∈ T₀, Near f A d (v₀ b) (x₀ b))
    (m i : ℕ) :
    (T₀.filter fun b => Fits f A i m (v₀ b) (x₀ b)).card =
      ∑ l ∈ usable f A d i m, (block f A T₀ x₀ v₀ i m l).card := by
  let T := T₀.filter fun b => Fits f A i m (v₀ b) (x₀ b)
  have maps : Set.MapsTo (fun b => slot f A i m (v₀ b)) ↑T ↑(usable f A d i m) := by
    intro b g
    obtain ⟨j,w⟩ := mem_filter.mp (show b ∈ T from g)
    exact active_slot (e b j) (a b j) w
  simpa only [T,filter_filter,block] using (card_eq_sum_card_fiberwise maps)

theorem one_block (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (mp : 0 < m) (ma : m ≤ A.card) (md : m ≤ d) (C : ℕ)
    (e : ∀ b ∈ T₀, x₀ b ∈ A) (a : ∀ b ∈ T₀, Near f A d (v₀ b) (x₀ b))
    (large : A.card*d < C*T₀.card) :
    ∃ i l, m^2 ≤ 4100000*C*(block f A T₀ x₀ v₀ i m l).card := by
  by_contra! bad
  have step (i) : 4100000*C*(T₀.filter fun b => Fits f A i m (v₀ b) (x₀ b)).card ≤
      (usable f A d i m).card*m^2 := by
    rw [each_block e a m i,←smul_eq_mul (usable ..).card,←sum_const,mul_sum]
    exact sum_le_sum fun l _ => (bad i l).le
  have both := sum_le_sum (s := ranks A m) (fun i _ => step i)
  rw [←mul_sum,←sum_mul] at both
  have le := (Nat.mul_le_mul_left _ (copies f A v₀ x₀ T₀ m)).trans both
  have z : 4100000*C*T₀.card*m ≤ 4100000*A.card*d*m := by
    rw [mul_assoc (4100000*C)]
    exact le.trans (by rw [sq,←mul_assoc];exact Nat.mul_le_mul_right _ (block_count u c mp ma md))
  have t := Nat.le_of_mul_le_mul_right z mp
  rw [mul_assoc,mul_assoc] at t
  exact large.not_ge (Nat.le_of_mul_le_mul_left t (by decide))

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.copies
#print axioms OrchardRoots.Band.each_block
#print axioms OrchardRoots.Band.one_block
