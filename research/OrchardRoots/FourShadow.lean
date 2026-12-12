import FourRemoval

/-!
# A graph on four copies of the label set
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}

def Unique (T : Finset ι) (f : ι → Fin 4 → α) : Prop :=
  ∀ r ∈ T, ∀ s ∈ T, ∀ i j, i ≠ j → f r i = f s i → f r j = f s j → r = s

def graph (T : Finset ι) (f : ι → Fin 4 → α) : SimpleGraph (Fin 4 × α) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ r ∈ T, f r a.1 = a.2 ∧ f r b.1 = b.2
  symm := by
    constructor
    rintro _ _ ⟨n,r,e,u,v⟩
    exact ⟨n.symm,r,e,v,u⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

lemma hit (e : r ∈ T) (n : i ≠ j) : (graph T f).Adj (i,f r i) (j,f r j) :=
  ⟨n,r,e,rfl,rfl⟩

lemma avoid (u : Unique T f) (S : Finset ((Fin 4 × α) × Fin 4 × α))
    (sm : S.card < T.card) :
    ∃ r ∈ T, ∀ i j, i ≠ j → ((i,f r i),(j,f r j)) ∉ S := by
  by_contra! no
  choose! i j n a using no
  apply sm.not_ge
  refine card_le_card_of_injOn (fun r => ((i r,f r (i r)),(j r,f r (j r)))) a ?_
  intro r er s es eq
  obtain ⟨b,c⟩ := Prod.mk.inj eq
  obtain ⟨v,w⟩ := Prod.mk.inj b
  obtain ⟨x,y⟩ := Prod.mk.inj c
  rw [← v] at w
  rw [← x] at y
  exact u r er s es _ _ (n _ er) w y

lemma packed [Fintype α] (u : Unique T f) (mass : (Fintype.card α)^2 ≤ C*T.card) :
    Packed (graph T f) (16*C) := by
  intro S n
  rw [Fintype.card_prod,Fintype.card_fin,mul_pow,mul_assoc 16,show 4^2 = (16:ℕ) by decide] at n
  have t : C*S.card < C*T.card :=
    (lt_of_mul_lt_mul_left n (by decide)).trans_le mass
  have s := lt_of_mul_lt_mul_left t (Nat.zero_le _)
  obtain ⟨r,e,a⟩ := avoid u S s
  exact ⟨(0,f r 0),(1,f r 1),(2,f r 2),(3,f r 3),
    ⟨hit e (by decide),hit e (by decide),hit e (by decide),hit e (by decide),
      hit e (by decide),hit e (by decide)⟩,a _ _ (by decide),a _ _ (by decide),
    a _ _ (by decide),a _ _ (by decide),a _ _ (by decide),a _ _ (by decide)⟩

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.avoid
#print axioms OrchardRoots.Frame.packed
