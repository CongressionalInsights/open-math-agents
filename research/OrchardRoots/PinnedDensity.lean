import WholePlacements

/-!
# On most of a dense sample the same bounded number of complete placements works for any pivots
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

def supports (S B : Finset ℝ²) (T : Finset Sweep.Line) : Prop :=
  ∀ l ∈ T, l ∈ four B ∧ ∀ p ∈ S, p ∈ l → p ∈ B

lemma dense_restriction (sub : ∀ l ∈ T, l ∈ four S) (R : ℕ) :
    ∃ U ⊆ T, ∃ B ⊆ S, supports S B U ∧ Busy B U R ∧
      R*T.card ≤ R*U.card + S.card^2 ∧ (U.Nonempty → S.card ≤ R*B.card) := by
  let H := fun l : Sweep.Line => S.filter fun p => p ∈ l
  obtain ⟨U,ut,thick,cost⟩ := Sweep.trim (S := T) H
    (A := S) (fun _ _ => filter_subset ..) R S.card
  let B := U.biUnion H
  have bs : B ⊆ S := by
    intro p hp
    obtain ⟨l,_,m⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp m).1
  have r (l) (hl : l ∈ U) (p) (ps : p ∈ S) (pl : p ∈ l) : p ∈ B :=
    mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨ps,pl⟩⟩
  have all : supports S B U :=
    fun l hl => ⟨mem_after_restriction bs (sub _ (ut hl)) (r l hl),r l hl⟩
  have deg (p) (hp : p ∈ B) : S.card ≤ R*(star U p).card := by
    obtain ⟨l,hl,m⟩ := mem_biUnion.mp hp
    refine (thick _ hl _ m).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro j hj
    simp only [H,mem_filter,star] at hj ⊢
    exact ⟨hj.1,hj.2.2⟩
  refine ⟨U,ut,B,bs,all,fun p hp => (card_le_card bs).trans (deg _ hp),by rwa [sq],?_⟩
  rintro ⟨l,hl⟩
  obtain ⟨p,hp,_⟩ := third_point (all _ hl).1 0 0
  refine (deg _ hp).trans (Nat.mul_le_mul_left _ ?_)
  have h := pencil_bound (S := B) (A := U) (fun _ e => (all _ e).1) hp
  change 3*(star U p).card ≤ B.card-1 at h
  omega

/-- With at least n²/C lines, keep one common subfamily with at least
a 1-1/h fraction. Every pivot assignment on it has at most 6^(6hC)
complete placements on the full retained point set. -/
theorem pinned_density (C h : ℕ) (cp : 0 < C) (hp : 2 ≤ h) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Sweep.Line},
      N ≤ S.card → (∀ l ∈ T, l ∈ four S) → S.card^2 ≤ C*T.card →
      ∃ U ⊆ T, ∃ B ⊆ S, supports S B U ∧ h*(T.card-U.card) ≤ T.card ∧
        ∀ q, History.Marked B U q → ∃ H : Finset (ℝ² → ℝ²),
          H.card ≤ 6^(6*(h*C)) ∧ (∀ g ∈ H, ∃ L, Placement B U q g L) ∧
            ∀ (g : ℝ² → ℝ²) (L : Sweep.Line → Sweep.Line), Placement B U q g L →
              ∃ f ∈ H, ∀ p ∈ B, g p = f p := by
  have hc : 0 < h*C := Nat.mul_pos (by omega) cp
  obtain ⟨M,k⟩ := whole_placements _ hc
  refine ⟨h*C*M+1,?_⟩
  intro S T big sub mass
  obtain ⟨U,ut,B,bs,r,busy,cost,d⟩ := dense_restriction sub (h*C)
  have loss : h*(T.card-U.card) ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ cp
    rw [←mul_assoc,mul_comm C h,Nat.mul_sub]
    have e := cost.trans (Nat.add_le_add_left mass _)
    omega
  have n : 0 < S.card := by omega
  have ne : U.Nonempty := by
    by_contra! no
    have t := Motion.dense_nonempty n mass
    rw [no,card_empty,Nat.sub_zero] at loss
    have j := Nat.mul_le_mul_right T.card hp
    have := card_pos.mpr t
    omega
  have mb : M ≤ B.card :=
    Nat.le_of_mul_le_mul_left ((show h*C*M ≤ S.card by omega).trans (d ne)) hc
  exact ⟨U,ut,B,bs,r,loss,fun _ piv => k mb (fun _ e => (r _ e).1) piv busy⟩

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.pinned_density
