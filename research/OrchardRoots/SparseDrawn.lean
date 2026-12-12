import CubicFaces

/-!
# Cubic capture when one face has eight regular marked points
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section


lemma count_scaled {I X : Type} [DecidableEq X] {S : Finset I} (f : I → X) (k a c : ℕ)
    (h : (S.image f).card ≤ a)
    (one : ∀ b ∈ S, ∀ U ⊆ S, (∀ i ∈ U, f i = f b) → k*U.card ≤ c) :
    k*S.card ≤ a*c := by
  have m : Set.MapsTo f (↑S) (↑(S.image f)) := fun _ b => mem_image_of_mem f b
  rw [card_eq_sum_card_fiberwise m,mul_sum]
  refine (sum_le_sum (g := fun _ => c) ?_).trans ?_
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact one b hb _ (filter_subset ..) fun _ ha => (mem_filter.mp ha).2
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

theorem count_good (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k K : ℕ}
    {F : Curves} {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoids A n K 3 →
    (∀ a ∈ S, Sound F a) → K*S.card ≤ n^3 * (K*(m*n*k^2)+m*n^2) := by
  obtain ⟨m,lim⟩ := cover_corners D
  refine ⟨m,?_⟩
  intro L A n k K F S inA le cap size g ok f av good
  apply count_scaled Diagram.key _ _ _ (key_size inA le g)
  intro c hc T ts same
  have h := lim (F 0) (F 1) (F 2) (F 3) (F 4) (size 0) (size 1) (size 2) (size 3) (size 4)
    (sign F c 6) (sign F c 7) (step (sign F c 6) (sign F c 5) (sign F c 7)) 1
  refine h.count cap le av (tipOf F) ?_ ?_ ?_
  · exact fun _ ha => good_tip (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (good _ (ts ha))
  · intro a ha
    have z := inA (g a (ts ha)).near₀
    exact ⟨z.1,z.2.2⟩
  intro a ha b hb e
  exact (g _ (ts ha)).by_key (g _ (ts hb))
    ((same _ ha).trans (same _ hb).symm) (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem sparse_drawn (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P} {n : ℕ}
    {F : Curves} {S : Finset Diagram}, N ≤ n → Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoids A n K 3 → C*S.card < n^5 := by
  obtain ⟨m,good⟩ := count_good D
  obtain ⟨b,bad⟩ := count_bad D
  let K := C*m+1
  have kp : 0 < K := by unfold K; omega
  refine ⟨K,C*K*(m*k^2+b*k)+1,kp,?_⟩
  intro L A n F S hn inA le cap size g ok f av
  have n0 : 0 < n := by omega
  have tot : K*S.card ≤ n^3*(K*(m*n*k^2)+m*n^2) + K*(n^4*(b*k)) := by
    let U := S.filter fun a => Sound F a
    let V := S.filter fun a => ¬Sound F a
    have u : U ⊆ S := filter_subset ..
    have v : V ⊆ S := filter_subset ..
    rw [← show U.card + V.card = S.card from card_filter_add_card_filter_not (Sound F),mul_add]
    exact Nat.add_le_add (good inA le cap size (fun _ h => g _ (u h)) (fun _ h => ok _ (u h))
      (fun _ h => f _ (u h)) av (fun _ h => (mem_filter.mp h).2))
      (Nat.mul_le_mul_left _ (bad inA le cap size (fun _ h => g _ (v h))
        (fun _ h => ok _ (v h)) (fun _ h => f _ (v h)) (fun _ h => (mem_filter.mp h).2)))
  apply lt_of_mul_lt_mul_left (a := K) _ (by omega)
  calc
    K*(C*S.card) = C*(K*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tot
    _ = C*m*n^5 + (C*K*(m*k^2+b*k))*n^4 := by ring
    _ < C*m*n^5 + n*n^4 := Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (show C*K*(m*k^2+b*k) < n by omega) (by positivity)) _
    _ = K*n^5 := by unfold K;ring

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.count_good
#print axioms OrchardRoots.Web.sparse_drawn
