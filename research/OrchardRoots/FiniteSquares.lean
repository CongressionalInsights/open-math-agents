import FrameCharges

/-!
# Counting inside a common finite subset of labels
-/

namespace OrchardRoots.Frame
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} {T U : Finset ι} {m C K : ℕ} {j i : Fin 4}
    {r s l k : ι} {f : ι → Fin 4 → α} {a b c d : Fin 4 × α}
variable {u v : ι × ι} {E F : Finset (ι × ι)} {p : Order4} {A : Finset α}

lemma Unique.size (g : Unique T f) (b : ∀ r ∈ T, ∀ i, f r i ∈ A) :
    T.card ≤ A.card^2 := by
  rw [sq,←card_product]
  apply card_le_card_of_injOn (fun r => (f r 0,f r 1))
  · exact fun _ e => mem_product.mpr ⟨b _ e 0,b _ e 1⟩
  intro r i s j eq
  exact g _ i _ j 0 1 (by decide) (Prod.mk.inj eq).1 (Prod.mk.inj eq).2

theorem finite_squares (C : ℕ) (cp : 0 < C) :
    ∃ K : ℕ, 0 < K ∧ ∀ {α ι : Type} {A : Finset α} {T : Finset ι}
        {f : ι → Fin 4 → α}, Unique T f → (∀ r ∈ T, ∀ i, f r i ∈ A) →
        A.card^2 ≤ C*T.card → T.card^2 ≤ K*(squares T f).card := by
  obtain ⟨K,p,w⟩ := square_density C cp
  refine ⟨K,p,?_⟩
  intro α ι A T f g b m
  rcases A.eq_empty_or_nonempty with e|⟨x,a⟩
  · have q := g.size b
    rw [e,card_empty] at q
    rw [show T.card = 0 by simpa using q]
    exact Nat.zero_le _
  let F := fun (r : ι) (i : Fin 4) => if y : r ∈ T then (⟨f r i,b r y i⟩ : A) else ⟨x,a⟩
  have lock {r s} (e : r ∈ T) (z : s ∈ T) (i : Fin 4) (h : F r i = F s i) :
      f r i = f s i := by simpa [F,e,z] using congrArg Subtype.val h
  have y : Unique T F :=
    fun _ e _ i j k n l r => g _ e _ i j k n (lock e i j l) (lock e i k r)
  have z : squares T F ⊆ squares T f := by
    intro v h
    obtain ⟨i,s⟩ := mem_filter.mp h
    obtain ⟨j,k⟩ := mem_product.mp i
    refine mem_filter.mpr ⟨i,?_⟩
    intro d u z a
    obtain ⟨r,er,l,m⟩ := s d u z a
    exact ⟨r,er,lock er j d l,lock er k u m⟩
  have n := w y (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe] at n
  exact (Nat.pow_le_pow_left (g.size b) 2).trans
    ((show (A.card^2)^2 = A.card^4 by ring).le.trans (n.trans (Nat.mul_le_mul_left _ (card_le_card z))))

lemma window_budget (T : Finset ι) (E : Finset (ι × ι)) (K N : ℕ)
    (localBound : ∀ l ∈ T, K*(T.filter fun k => (l,k) ∈ E).card ≤ N) :
    K*(within T E).card ≤ T.card*N := by
  have h : (within T E).card = ∑ l ∈ T, (T.filter fun k => (l,k) ∈ E).card := by
    unfold within
    rw [card_filter,sum_product]
    exact sum_congr rfl fun _ _ => (card_filter ..).symm
  rw [h,mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum localBound

theorem good_row (g : Unique T f) (b : ∀ r ∈ T, ∀ i, f r i ∈ A)
    (m : T.card^2 ≤ K*(squares T f).card)
    (e : 1024*K*(within T E).card ≤ T.card^2)
    (a : 1024*K*((within T F).card*A.card) ≤ T.card^2)
    (non : T.Nonempty) :
    ∃ r ∈ T, T.card ≤ 2*K*(T.filter fun s => (r,s) ∈ kept T f E F).card := by
  by_contra! v
  have j := sum_lt_sum_of_nonempty non v
  have t : ∑ r ∈ T, (T.filter fun s => (r,s) ∈ kept T f E F).card = (kept T f E F).card := by
    have u : ((T ×ˢ T).filter (· ∈ kept T f E F)) = kept T f E F :=
      filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr ((filter_subset ..).trans (filter_subset ..)))
    have k : within T (kept T f E F) = kept T f E F := u
    have q : ∑ r ∈ T, (T.filter fun s => (r,s) ∈ kept T f E F).card = (within T (kept T f E F)).card := by
      unfold within
      rw [card_filter _ (T ×ˢ T),sum_product]
      exact sum_congr rfl fun _ _ => card_filter ..
    exact q.trans (congrArg card k)
  rw [←mul_sum,t,sum_const,smul_eq_mul,←sq,mul_assoc 2] at j
  have x := m.trans (Nat.mul_le_mul_left K (edits g b E F))
  rw [mul_add,mul_left_comm K 256,mul_add K] at x
  rw [mul_assoc 1024] at e a
  omega

end
end OrchardRoots.Frame

#print axioms OrchardRoots.Frame.finite_squares
#print axioms OrchardRoots.Frame.window_budget
#print axioms OrchardRoots.Frame.good_row
