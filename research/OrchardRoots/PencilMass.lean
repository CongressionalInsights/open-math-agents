import CrossingPencils

/-!
# From the common crossing locus to many axes in one pencil
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I B : Type} {s : Finset I} {p q v w : P} {d n k K : ℕ}
variable {a b c : Axis} {H : Finset Axis} {x z : I → Axis}
variable {g : Pencil} {A : Finset P} {y : I → P} {T U : Finset I}
variable {M : ℕ}

def Hit (T : Finset I) (x z : I → Axis) (d : ℕ) :=
  ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ d ∧ (CommonZeros F x T ∨ CommonZeros F z T)

def Found (s : Finset I) (x z : I → Axis) (d n K : ℕ) :=
  ∃ U ⊆ s, n^2 ≤ K*U.card ∧ Hit U x z d

lemma select_case {B : Type} {G : Finset B} {P : I → B → Prop}
    (hn : 0 < n) (mass : n^2 ≤ K*T.card) (u : G.card ≤ M)
    (cover : ∀ i ∈ T, ∃ g ∈ G, P i g) :
    ∃ g, ∃ U ⊆ T, n^2 ≤ K*M*U.card ∧ ∀ i ∈ U, P i g := by
  obtain ⟨j,hj⟩ := dense_nonempty hn mass
  obtain ⟨b,hb,_⟩ := cover j hj
  have : Nonempty ↥G := ⟨b,hb⟩
  have f (i) (hi : i ∈ T) : ∃ b : G, P i b := by
    obtain ⟨b,h,g⟩ := cover i hi
    exact ⟨⟨b,h⟩,g⟩
  choose! c h using f
  obtain ⟨a,U,ut,m,p⟩ := color c hn mass
  rw [Fintype.card_coe] at m
  refine ⟨a,U,ut,m.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u)),?_⟩
  intro i hi
  rw [←p i hi]
  exact h i (ut hi)

lemma first_pencil (hn : 0 < n) (mass : n^2 ≤ K*T.card)
    (frame : Frame T x z H) (size : H.card ≤ M)
    (ok : ∀ i ∈ T, (x i).good) (good : ∀ i ∈ T, (z i).good) :
    Found T x z (complexity M+1) n (K*(complexity M+3)) ∨
      ∃ g : Pencil, ∃ U ⊆ T, n^2 ≤ K*(complexity M+3)*U.card ∧ ∀ i ∈ U, g.holds (z i) := by
  obtain ⟨F,nz,d,r⟩ := crossings frame size ok good
  have enough : n^2 ≤ K*(complexity M+3)*T.card := mass.trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right K (by omega)))
  rcases r with q|h
  · exact Or.inl ⟨T,Subset.rfl,enough,F,nz,by omega,Or.inl q⟩
  by_cases all : ∀ j ∈ T, value F (z j).base = 0
  · exact Or.inl ⟨T,Subset.rfl,enough,F,nz,by omega,Or.inr all⟩
  push Not at all
  obtain ⟨b,hb,G,sz,cover⟩ := cover_crossings h good all
  obtain ⟨g,U,us,t,k⟩ := select_case hn mass (M := complexity M+3) (by omega : G.card ≤ _) cover
  cases g with
  | none =>
    have dg : b.eqn.totalDegree = 1 := edge_degree (Axis.neq hb)
    exact Or.inl ⟨U,us,t,b.eqn,(edge_prime (Axis.neq hb)).ne_zero,by omega,Or.inr k⟩
  | some g => exact Or.inr ⟨g,U,us,t,k⟩

lemma either_side (P : I → Prop) (mass : n^2 ≤ K*T.card) :
    (∃ U ⊆ T, n^2 ≤ 2*K*U.card ∧ ∀ i ∈ U, P i) ∨
    (∃ U ⊆ T, n^2 ≤ 2*K*U.card ∧ ∀ i ∈ U, ¬P i) := by
  by_cases m : n^2 ≤ 2*K*(T.filter P).card
  · exact Or.inl ⟨T.filter P,filter_subset ..,m,fun _ h => (mem_filter.mp h).2⟩
  refine Or.inr ⟨T.filter (fun i => ¬ P i),filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  rw [← card_filter_add_card_filter_not P,mul_add] at mass
  rw [mul_assoc] at m ⊢
  omega

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.first_pencil
