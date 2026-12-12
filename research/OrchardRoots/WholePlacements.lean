import SeedControl
import ExactLists

/-!
# Uniformly many complete realizations, with room for different ambient sets
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
open History (Trio)
variable {S : Finset ℝ²} {T U : Finset Sweep.Line} {l r : Sweep.Line}
  {x z q : Sweep.Line → ℝ²} {g : ℝ² → ℝ²} {L : Sweep.Line → Sweep.Line}
  {f : Fin 7 → ℝ² → ℝ²} {w : Fin 7 → Sweep.Line → Sweep.Line}
variable {g' : ℝ² → ℝ²} {L' : Sweep.Line → Sweep.Line} {p a b : ℝ²} {C : ℕ}
variable {A B D : Finset ℝ²} {i j : ℕ}

/-- As functions on S the admissible placements form a set of size
at most 6^(6*C). Every representative is itself admissible. -/
theorem whole_placements (C : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line} {q : Sweep.Line → ℝ²},
      N ≤ S.card → (∀ l ∈ T, l ∈ four S) → History.Marked S T q → Busy S T C →
      ∃ H : Finset (ℝ² → ℝ²), H.card ≤ 6^(6*C) ∧
        (∀ h ∈ H, ∃ L, Placement S T q h L) ∧
        ∀ (g : ℝ² → ℝ²) (L : Sweep.Line → Sweep.Line), Placement S T q g L →
          ∃ h ∈ H, ∀ p ∈ S, g p = h p := by
  obtain ⟨N,lists⟩ := exact_lists C cp
  refine ⟨max N (2*C),?_⟩
  intro S T q big sub piv busy
  obtain ⟨n,c⟩ := max_le_iff.mp big
  obtain ⟨A,s,m,control⟩ := seed_control sub piv busy cp c
  obtain ⟨R,size,all⟩ := lists n sub piv busy
  let V : Finset (↥A → ℝ²) := Fintype.piFinset (fun p : ↥A => R p.val)
  have bound : V.card ≤ 6^(6*C) := by
    apply le_trans (b := 6^A.card) _ (Nat.pow_le_pow_right (by decide) m)
    rw [show V = Fintype.piFinset (fun p : ↥A => R p.val) by rfl,Fintype.card_piFinset]
    simpa only [prod_const,card_univ,Fintype.card_coe] using
      (prod_le_prod' (s := (univ : Finset ↥A)) (fun p _ => size p.val))
  let U := V.filter fun t => ∃ g L, Placement S T q g L ∧ ∀ p : ↥A, g p.val = t p
  choose! h L place read using fun t (ht : t ∈ U) => (mem_filter.mp ht).2
  refine ⟨U.image h,card_image_le.trans ((card_filter_le ..).trans bound),?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨_,place t ht⟩
  intro g M p
  let t : ↥A → ℝ² := fun x => g x.val
  have v : t ∈ V := Fintype.mem_piFinset.mpr fun x => all g M p _ (s x.property)
  have u : t ∈ U := mem_filter.mpr ⟨v,g,M,p,fun _ => rfl⟩
  exact ⟨h t,mem_image_of_mem _ u,control p (place t u) (fun x hx => (read t u ⟨x,hx⟩).symm)⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.whole_placements
