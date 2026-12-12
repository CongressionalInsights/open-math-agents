import Green

/-!
# Linear choice of label pairs gives simultaneous invertibility
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Green69_green_69_R1_H2_R1

variable {I X J : Type} [DecidableEq X] {D : Finset I} {A : Finset X} {a b p : I → X}
  {n C B : ℕ}

lemma force_value (ne : A.Nonempty) (sz : A.card = n) (np : 0 < n)
    (mem : ∀ i ∈ D, p i ∈ A)
    (inj : ∀ i ∈ D, ∀ j ∈ D, a i = a j → p i = p j → i = j)
    (mass : n^2 ≤ C*D.card) (small : (D.image fun i => (a i,b i)).card ≤ B*n) :
    ∃ U ⊆ D, n^2 ≤ (C^2*B)*U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, a i = a j → b i = b j := by
  obtain ⟨U,sub,h,good⟩ := select_witness A D a p (fun i => (a i,b i)) ne mem
    inj (fun _ _ _ _ e => (Prod.mk.inj e).1)
  rw [sz] at h
  refine ⟨U,sub,?_,fun _ i _ j e => (Prod.mk.inj (good _ i _ j e)).2⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n^2 by positivity)
  calc
    n^2*n^2 = (n^2)^2 := (sq _).symm
    _ ≤ (C*D.card)^2 := Nat.pow_le_pow_left mass _
    _ = C^2*D.card^2 := mul_pow ..
    _ ≤ C^2*(B*n*(n*U.card)) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ small))
    _ = _ := by ring

lemma lock_label (ne : A.Nonempty) (sz : A.card = n) (np : 0 < n)
    (mem : ∀ i ∈ D, p i ∈ A)
    (inj : ∀ i ∈ D, ∀ j ∈ D, a i = a j → p i = p j → i = j)
    (inj' : ∀ i ∈ D, ∀ j ∈ D, b i = b j → p i = p j → i = j)
    (mass : n^2 ≤ C*D.card) (small : (D.image fun i => (a i,b i)).card ≤ B*n) :
    ∃ U ⊆ D, n^2 ≤ ((C^2*B)^2*B)*U.card ∧
      ∀ i ∈ U, ∀ j ∈ U, a i = a j ↔ b i = b j := by
  obtain ⟨V,vd,m,ab⟩ := force_value ne sz np mem inj mass small
  have tiny : (V.image fun i => (b i,a i)).card ≤ B*n := by
    have e : V.image (fun i => (b i,a i)) ⊆
        (D.image fun i => (a i,b i)).image Prod.swap := by
      intro q h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem Prod.swap (mem_image_of_mem _ (vd hi))
    exact (card_le_card e).trans (card_image_le.trans small)
  obtain ⟨U,uv,w,ba⟩ := force_value ne sz np (fun i hi => mem i (vd hi))
    (fun i hi j hj => inj' i (vd hi) j (vd hj)) m tiny
  exact ⟨U,uv.trans vd,w,fun i hi j hj => ⟨ab i (uv hi) j (uv hj),ba i hi j hj⟩⟩

theorem lock_word (s : Finset J) (j₀ : J) (C B : ℕ) (cp : 0 < C) (bp : 0 < B) :
    ∃ K : ℕ, 0 < K ∧ ∀ {I X : Type} [DecidableEq X] {A : Finset X} {D : Finset I}
      {p : I → X} {a : J → I → X},
    0 < A.card → (∀ i ∈ D, p i ∈ A) →
    (∀ l, ∀ i ∈ D, ∀ j ∈ D, a l i = a l j → p i = p j → i = j) →
    (∀ l, (D.image fun i => (a j₀ i,a l i)).card ≤ B*A.card) →
    A.card^2 ≤ C*D.card →
      ∃ U ⊆ D, A.card^2 ≤ K*U.card ∧
        ∀ l ∈ s, ∀ i ∈ U, ∀ j ∈ U, a j₀ i = a j₀ j ↔ a l i = a l j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨C,cp,?_⟩
    intro I X _ A D p a _ _ _ _ m
    exact ⟨D,Subset.rfl,m,by simp⟩
  | @insert l s _ ih =>
    obtain ⟨K,kp,H⟩ := ih
    refine ⟨(K^2*B)^2*B,by positivity,?_⟩
    intro I X _ A D p a np mem inj small mass
    obtain ⟨V,vd,m,prev⟩ := H np mem inj small mass
    have tiny := (card_le_card (image_mono (fun i => (a j₀ i,a l i)) vd)).trans (small l)
    obtain ⟨U,uv,q,last⟩ := lock_label (card_pos.mp np) rfl np (fun i h => mem i (vd h))
      (fun i h j k => inj j₀ i (vd h) j (vd k)) (fun i h j k => inj l i (vd h) j (vd k)) m tiny
    refine ⟨U,uv.trans vd,q,?_⟩
    intro t ht i hi j hj
    rcases mem_insert.mp ht with rfl|hold
    · exact last i hi j hj
    exact prev t hold i (uv hi) j (uv hj)

end
end OrchardRoots.History

#print axioms OrchardRoots.History.lock_word
