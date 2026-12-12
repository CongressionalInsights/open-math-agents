import SlotAxis

/-!
# Uniform three-position or room capture at one prescribed slot
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}

def Paired (A : Finset P) (S : Finset I) (x z : I → ι → P) (y : I → P) :=
  (∃ s, Table A S x z y s) ∧ (∃ t, Table A S z x y t)

lemma Paired.sub (o : Paired A S x z y) (t : T ⊆ S) : Paired A T x z y := by
  obtain ⟨⟨s,h⟩,u,r⟩ := o
  exact ⟨⟨s,h.sub t⟩,u,r.sub t⟩

lemma Paired.inj (o : Paired A S x z y) {a : I} (ha : a ∈ S) :
    Function.Injective (x a) := by
  obtain ⟨_,h⟩ := o.1
  exact (h.cell a ha).distinct

abbrev Pick (ι : Type) := Option (Option (ι × ι))

def which (a b : ι → P) (i : ι) : Pick ι → Prop
  | none => Room a
  | some none => Room b
  | some (some (j,l)) =>
    i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ Straight a i j l ∧ Straight b i j l

variable [Fintype ι]

lemma option_at (m : 7 ≤ Fintype.card ι) {a b : ι → P} (u : Usable a i) (v : Usable b i) :
    ∃ d : Pick ι, which a b i d := by
  by_cases p : Room a
  · exact ⟨none,p⟩
  by_cases q : Room b
  · exact ⟨some none,q⟩
  obtain ⟨j,l,r⟩ := paired_slots m u v p q
  exact ⟨some (some (j,l)),r⟩

lemma two_others (m : 7 ≤ Fintype.card ι) (i : ι) :
    ∃ j l : ι, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  have big : 1 < (univ.erase i).card := by rw [card_erase_of_mem (mem_univ i),card_univ];omega
  obtain ⟨j,hj,l,hl,jl⟩ := one_lt_card.mp big
  exact ⟨j,l,(mem_erase.mp hj).1.symm,(mem_erase.mp hl).1.symm,jl⟩

theorem reach_either (ι : Type) [Fintype ι] (m : 7 ≤ Fintype.card ι)
    (k K : ℕ) (hk : 0 < k) (hp : 0 < K) (i : ι) :
    ∃ D B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P},
      N ≤ n → A.card ≤ n → Capped A k → Paired A S x z y → n^2 ≤ K*S.card →
      (∀ a ∈ S, Usable (x a) i) → (∀ a ∈ S, Usable (z a) i) →
      Reached S (fun a => x a i) D n B ∨ Reached S (fun a => z a i) D n B := by
  obtain ⟨j,l,ij,il,jl⟩ := two_others m i
  let R := K*Fintype.card (Pick ι)
  have rp : 0 < R := Nat.mul_pos hp Fintype.card_pos
  obtain ⟨d,B,N,bp,room⟩ := room_capture ι k R hk rp i j l ij il jl
  obtain ⟨D,L,M,_,straight⟩ := three_positions k R hk rp
  refine ⟨max d D,max B L,max N M+1,by omega,?_⟩
  intro I n A S x z y big an cap o mass ux uz
  have pick (a) (ha : a ∈ S) :
      ∃ d ∈ (univ : Finset (Pick ι)), which (x a) (z a) i d := by
    obtain ⟨q,h⟩ := option_at m (ux a ha) (uz a ha)
    exact ⟨q,mem_univ _,h⟩
  obtain ⟨r,T,ts,t,g⟩ := select_case (by omega : 0 < n) mass (le_of_eq card_univ) pick
  obtain ⟨⟨s,h⟩,w,f⟩ := o.sub ts
  rcases r with _|(_|⟨u,v⟩)
  · exact Or.inl ((room (by omega) an cap h t g).mono ts (le_max_left ..) (le_max_left ..))
  · exact Or.inr ((room (by omega) an cap f t g).mono ts (le_max_left ..) (le_max_left ..))
  obtain ⟨a,ha⟩ := dense_nonempty (by omega : 0 < n) t
  simp only [which] at g
  obtain ⟨e,r,p,_⟩ := g a ha
  have recs := axis_records h e r p (fun b hb => (g b hb).2.2.2)
  obtain ⟨U,ut,du,F,nz,deg,fst|snd⟩ := straight (by omega) an cap recs t
  · exact Or.inl ⟨F,nz,deg.trans (le_max_right ..),U,ut.trans ts,
      du.trans (Nat.mul_le_mul_right _ (le_max_right ..)),fst⟩
  exact Or.inr ⟨F,nz,deg.trans (le_max_right ..),U,ut.trans ts,
    du.trans (Nat.mul_le_mul_right _ (le_max_right ..)),snd⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.reach_either
