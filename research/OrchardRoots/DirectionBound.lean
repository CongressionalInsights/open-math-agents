import SharedDirections

/-!
# A conditional direction count in three-space

The incidence input is proved, separately, from the upstream Erdős 1069 file.
Here the threshold and all the discarded counts are uniform in the sample.
-/
namespace OrchardRoots.Spatial
open Finset
open scoped Classical

lemma combine {n C k B m t u : ℕ} (pos : 0 < n)
    (hb : 0 < B) (le : 4*C^2*k^2 ≤ B) (large : 4*C^2*(k+1) ≤ n)
    (cs : m^2 ≤ n*t) (count : B*t ≤ B*u+B*(k+1)*n^2+k^2*n^3)
    (few : 2*C^2*u < n^3) : C*m < n^2 := by
  have one : 4*C^2*(B*(k+1)*n^2) ≤ B*n^3 := by
    calc
      _ = (B*n^2)*(4*C^2*(k+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ large).trans_eq (by ring)
  have two : 4*C^2*(k^2*n^3) ≤ B*n^3 := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ le
  have three : 4*C^2*(B*u) < 2*B*n^3 := by
    rw [show 4*C^2*(B*u) = 2*B*(2*C^2*u) by ring]
    exact Nat.mul_lt_mul_of_pos_left few (by positivity)
  have main : C^2*t < n^3 := by
    apply lt_of_mul_lt_mul_left (a := 4*B) _ (by positivity)
    calc
      _ = 4*C^2*(B*t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ count
      _ < _ := by nlinarith only [one,two,three]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  calc
    _ = C^2*m^2 := mul_pow ..
    _ ≤ C^2*(n*t) := Nat.mul_le_mul_left _ cs
    _ = n*(C^2*t) := by ring
    _ < n*n^3 := Nat.mul_lt_mul_of_pos_left main pos
    _ = _ := by ring

/-- The case of directions with distinct abscissae. -/
theorem sparse_separated (st : SecantBound) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → separated D →
      C*(edges P R D).card < n^2 := by
  let B := 4*C^2*k^2
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨N,lim⟩ := active_sparse st k B (2*C^2) hk hb (by positivity)
  refine ⟨max N (4*C^2*(k+1)),?_⟩
  intro n hn P R D pn rn dn cp cr cd sep
  have large := (le_max_right ..).trans hn
  have pos : 0 < n := lt_of_lt_of_le (by positivity) large
  have few := lim n ((le_max_left ..).trans hn) P R D pn rn dn cp cr cd sep
  exact combine pos hb le_rfl large ((energy P R D).trans (Nat.mul_le_mul_right _ rn))
    (common_bound cr cd sep pn rn) few

lemma vertical_bound {D : Finset Plane} {k : ℕ} (cap : Capped D k) (x : ℝ) :
    (D.filter fun d => d.1 = x).card ≤ k := by
  apply cap _ (filter_subset ..) (x,0) (0,1)
  intro p hp
  refine ⟨p.2,?_⟩
  ext <;> simp [(mem_filter.mp hp).2]

/-- Keep a direction of maximum weight for each abscissa. -/
lemma separated_sublist (D : Finset Plane) {k : ℕ} (cap : Capped D k) (w : Plane → ℕ) :
    ∃ E ⊆ D, separated E ∧ (∑ d ∈ D, w d) ≤ k*∑ d ∈ E, w d := by
  let X := D.image fun d => d.1
  let F := fun x => D.filter fun d => d.1 = x
  have claim : ∀ x ∈ X, ∃ d ∈ F x, ∀ e ∈ F x, w e ≤ w d := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact exists_max_image _ w ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  choose! g hg high using claim
  have fst : ∀ x ∈ X, (g x).1 = x := fun _ hx => (mem_filter.mp (hg _ hx)).2
  have inj : Set.InjOn g (↑X) := by
    intro x hx y hy eq
    exact (fst x hx).symm.trans ((congrArg Prod.fst eq).trans (fst y hy))
  refine ⟨X.image g,image_subset_iff.mpr (fun _ h => (mem_filter.mp (hg _ h)).1),?_,?_⟩
  · intro d hd e he eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact congrArg g ((fst x hx).symm.trans (eq.trans (fst y hy)))
  rw [sum_image inj, mul_sum]
  have sum : (∑ x ∈ X, ∑ d ∈ F x, w d) = ∑ d ∈ D, w d := by
    exact sum_fiberwise_of_maps_to (g := fun d : Plane => d.1)
      (fun _ h => mem_image_of_mem _ h) w
  rw [← sum]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ _ ∈ F x, w (g x) := sum_le_sum (high x hx)
    _ = (F x).card * w (g x) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (vertical_bound cap x)

/-- Edge weights respect the actual direction of each ordered pair. -/
lemma reduce_vertical (P R : Finset Space) {D : Finset Plane} {k : ℕ} (cap : Capped D k) :
    ∃ E ⊆ D, separated E ∧ (edges P R D).card ≤ k*(edges P R E).card := by
  let T := (P ×ˢ R).filter fun x => x.1.1 ≠ x.2.1
  let w := fun d => (T.filter fun x => direction x = d).card
  have count (Z : Finset Plane) : (∑ d ∈ Z, w d) = (edges P R Z).card := by
    refine (sum_card_fiberwise_eq_card_filter T Z direction).trans ?_
    congr 1
    rw [show T = (P ×ˢ R).filter (fun x => x.1.1 ≠ x.2.1) from rfl,filter_filter]
    unfold edges valid direction
    exact congrArg (fun inst => @filter _ (fun x : Base => x.1.1 ≠ x.2.1 ∧ dir x.1 x.2 ∈ Z)
      inst (P ×ˢ R)) (Subsingleton.elim _ _)
  obtain ⟨E,sub,sep,le⟩ := separated_sublist D cap w
  rw [count,count] at le
  exact ⟨E,sub,sep,le⟩

theorem direction_bound_of_secants (st : SecantBound) (k C : ℕ) (hk : 0 < k) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P R : Finset Space) (D : Finset Plane),
      P.card ≤ n → R.card ≤ n → D.card ≤ n →
      Capped P k → Capped R k → Capped D k → C * (edges P R D).card < n^2 := by
  obtain ⟨N,h⟩ := sparse_separated st k (C*k) hk (by positivity)
  refine ⟨N,?_⟩
  intro n hn P R D pn rn dn cp cr cd
  obtain ⟨E,sub,sep,bound⟩ := reduce_vertical P R cd
  have ce : Capped E k := fun T ht => cd T (Subset.trans ht sub)
  have s := h n hn P R E pn rn ((card_le_card sub).trans dn) cp cr ce sep
  rw [mul_assoc] at s
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) s

end OrchardRoots.Spatial
