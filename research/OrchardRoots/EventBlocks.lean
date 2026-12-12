import OneBlock

/-!
# Each original event occurs in at most one block for each of m ranks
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


abbrev Label := Σ _ : ℕ, ℕ

def labels (f : Wires α) (A : Finset α) (d m : ℕ) :=
  (ranks A m).sigma fun i => usable f A d i m

def member (f : Wires α) (A : Finset α) (T : Finset β) (x : β → α) (v : β → ℝ)
    (m : ℕ) (l : Label) := block f A T x v l.1 m l.2

lemma total_blocks (u : Set.InjOn f.speed ↑A) (c : Cap f A 4)
    (mp : 0 < m) (ma : m ≤ A.card) (md : m ≤ d) :
    (labels f A d m).card*m ≤ 4100000*A.card*d := by
  rw [labels,card_sigma]
  exact block_count u c mp ma md

lemma many_uses (e : ∀ b ∈ T₀, x₀ b ∈ A) (a : ∀ b ∈ T₀, Near f A d (v₀ b) (x₀ b))
    (m : ℕ) :
    T₀.card*m ≤ ∑ l ∈ labels f A d m, (member f A T₀ x₀ v₀ m l).card := by
  rw [labels,sum_sigma]
  exact (copies f A v₀ x₀ T₀ m).trans_eq (sum_congr rfl fun i _ => each_block e a _ i)

lemma few_uses (f : Wires α) (A : Finset α) (T : Finset β)
    (x : β → α) (v : β → ℝ) (m : ℕ) (J : Finset Label)
    (b : β) (hb : ∀ j ∈ J, b ∈ member f A T x v m j) : J.card ≤ m := by
  let k := (above f A (v b) (x b)).card
  have sz : (Ioc k (k+m)).card = m := by rw [Nat.card_Ioc,Nat.add_sub_cancel_left]
  refine le_trans (card_le_card_of_injOn Sigma.fst ?_ ?_) sz.le
  · exact fun j e => mem_Ioc.mpr (mem_filter.mp (hb j e)).2.1
  rintro ⟨i,l⟩ eh ⟨i',l'⟩ eh' he
  change i = i' at he
  subst i'
  have u := (mem_filter.mp (hb _ eh)).2.2
  have w := (mem_filter.mp (hb _ eh')).2.2
  have z : l = l' := u.symm.trans w
  rw [z]

end
end OrchardRoots.Band

#print axioms OrchardRoots.Band.total_blocks
#print axioms OrchardRoots.Band.many_uses
#print axioms OrchardRoots.Band.few_uses
