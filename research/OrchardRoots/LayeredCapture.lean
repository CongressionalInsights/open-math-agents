import TwoReached

/-!
# Bounded-curve capture for three nonpivot roles across seven or more layers
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}
variable {u : Fin 3 → I → ι → P}

lemma Layered.some_slot [Fintype ι] (m : 7 ≤ Fintype.card ι) (o : Layered A S u y)
    (a : I) (ha : a ∈ S) : ∃ i, ∀ r, Usable (u r a) i := by
  obtain ⟨i,h,b,c⟩ := shared_slot m ((o 0 1 (by decide)).inj ha)
    ((o 1 2 (by decide)).inj ha) ((o 2 0 (by decide)).inj ha)
  refine ⟨i,?_⟩
  intro r
  fin_cases r
  · exact h
  · exact b
  exact c

/-- The cap can exceed the number of layers. One layer and two of its
three nonpivot roles are on the same curve on many of the same records. -/
theorem layered_capture (ι : Type) [Fintype ι] (m : 7 ≤ Fintype.card ι)
    (k K : ℕ) (hk : 0 < k) (hp : 0 < K) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {u : Fin 3 → I → ι → P} {y : I → P},
      N ≤ n → A.card ≤ n → Capped A k → Layered A S u y → n^2 ≤ K*S.card →
      ∃ i, Double S u i d n L := by
  have pos : 0 < K*Fintype.card ι := Nat.mul_pos hp (by omega)
  choose D B N r using double_at ι m k _ hk pos
  refine ⟨univ.sup D,univ.sup B + 1,univ.sup N + 1,by omega,?_⟩
  intro I n A S u y big an cap o mass
  have cover (a) (ha : a ∈ S) : ∃ i ∈ univ, ∀ t, Usable (u t a) i := by
    obtain ⟨i,h⟩ := o.some_slot m a ha
    exact ⟨i,mem_univ _,h⟩
  obtain ⟨i,T,ts,d,b⟩ := select_case (by omega : 0 < n) mass (le_of_eq card_univ) cover
  have ni : N i ≤ n := (le_sup (f := N) (mem_univ i)).trans (by omega)
  have h := (r i).2 ni an cap (o.sub ts) d (fun t a ha => b a ha t)
  exact ⟨i,h.mono ts (le_sup (mem_univ i)) ((le_sup (f := B) (mem_univ i)).trans (by omega))⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.layered_capture
