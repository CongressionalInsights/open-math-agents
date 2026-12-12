import Mathlib

/-!
# Counting ordered records with two monotone indices
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

variable {H : Type}

def firstIn (X : Finset (H × ℕ × ℕ)) (u : H × ℕ × ℕ) :=
  ∀ b, (u.1,u.2.1,b) ∈ X → u.2.2 ≤ b

theorem chain_count (X : Finset (H × ℕ × ℕ)) (Y Z : Finset (H × ℕ))
    (a : ∀ h s t, (h,s,t) ∈ X → (h,s) ∈ Y)
    (b : ∀ h s t, (h,s,t) ∈ X → (h,t) ∈ Z)
    (ord : ∀ h s t u v, (h,s,t) ∈ X → (h,u,v) ∈ X → s < u → t ≤ v) :
    X.card ≤ Y.card + Z.card := by
  rw [←card_filter_add_card_filter_not (s := X) (firstIn X)]
  apply Nat.add_le_add
  · refine card_le_card_of_injOn (fun x => (x.1,x.2.1)) ?_ ?_
    · rintro ⟨h,s,t⟩ e
      exact a h s t (mem_filter.mp e).1
    rintro ⟨h,s,t⟩ x ⟨k,u,v⟩ y e
    change (h,s) = (k,u) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨m,f⟩ := mem_filter.mp x
    obtain ⟨n,g⟩ := mem_filter.mp y
    rw [show t = v from le_antisymm (f v n) (g t m)]
  refine card_le_card_of_injOn (fun x => (x.1,x.2.2)) ?_ ?_
  · rintro ⟨h,s,t⟩ e
    exact b h s t (mem_filter.mp e).1
  rintro ⟨h,s,t⟩ x ⟨k,u,v⟩ y e
  change (h,t) = (k,v) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨m,f⟩ := mem_filter.mp x
  obtain ⟨n,g⟩ := mem_filter.mp y
  rcases lt_trichotomy s u with d|d|d
  · exact (g (fun v hv => ord h s t u v m hv d)).elim
  · rw [d]
  exact (f (fun v hv => ord h u t s v n hv d)).elim

end
end OrchardRoots.History

#print axioms OrchardRoots.History.chain_count
