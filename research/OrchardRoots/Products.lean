import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of frequent right translations

In an arbitrary group, if `|A A⁻¹| ≤ K |A|`, at least `|A|/(2K)` elements d
have `|A ∩ A d⁻¹| ≥ |A|/(2K)`. Even long products of these elements have
a controlled number of values between A and its inverse.
-/
namespace OrchardRoots.Products
open Finset
open scoped Pointwise
variable {G : Type*} [Group G] [DecidableEq G]

/-- Count overlaps by summing squares on the shared ground set. -/
lemma overlap_sq {I X : Type*} [DecidableEq X] (S : Finset I) (U : Finset X)
    (p : I → Finset X) (h : ∀ i ∈ S, p i ⊆ U) :
    (∑ i ∈ S, (p i).card)^2 ≤ U.card *
      ∑ i ∈ S, ∑ j ∈ S, (p i ∩ p j).card := by
  let c := fun x => (S.filter fun i => x ∈ p i).card
  have fst : (∑ i ∈ S, (p i).card) = ∑ x ∈ U, c x := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := U) (fun i x => x ∈ p i))
    refine sum_congr rfl fun i hi => congrArg card ?_
    ext x
    change x ∈ p i ↔ x ∈ U.filter (fun y => y ∈ p i)
    rw [mem_filter]
    exact ⟨fun hx => ⟨h i hi hx,hx⟩, And.right⟩
  have snd : (∑ i ∈ S, ∑ j ∈ S, (p i ∩ p j).card) = ∑ x ∈ U, c x ^ 2 := by
    rw [← sum_product']
    refine Eq.trans ?_ ((sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S ×ˢ S) (t := U) (fun z x => x ∈ p z.1 ∧ x ∈ p z.2)).trans ?_)
    · refine sum_congr rfl fun z hz => congrArg card ?_
      ext x
      change x ∈ p z.1 ∩ p z.2 ↔ x ∈ U.filter (fun y => y ∈ p z.1 ∧ y ∈ p z.2)
      rw [mem_inter,mem_filter]
      exact ⟨fun hx => ⟨h z.1 (mem_product.mp hz).1 hx.1,hx⟩, And.right⟩
    · refine sum_congr rfl fun x _ => ?_
      dsimp [c]
      rw [sq, ← card_product]
      congr 1
      ext z
      simp [bipartiteBelow, and_and_and_comm]
  rw [fst,snd]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) U 1 c

def shifts (A : Finset G) (d : G) := A.filter fun a => a*d ∈ A

def frequent (A : Finset G) (c : ℕ) :=
  (A⁻¹ * A).filter fun d => A.card ≤ c * (shifts A d).card

lemma shifts_inv (A : Finset G) (d : G) : (shifts A d).card ≤ (shifts A d⁻¹).card := by
  refine card_le_card_of_injOn (fun a => a*d) ?_ (fun _ _ _ _ h => mul_right_cancel h)
  intro a ha
  obtain ⟨am,ad⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ad,by simpa using am⟩

lemma inv_mem_frequent {A : Finset G} {c : ℕ} {d : G} (h : d ∈ frequent A c) :
    d⁻¹ ∈ frequent A c := by
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨?_,hc.trans (Nat.mul_le_mul_left _ (shifts_inv ..))⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hm
  obtain ⟨y,hy,rfl⟩ := mem_inv.mp ha
  exact mem_mul.mpr ⟨b⁻¹,mem_inv.mpr ⟨b,hb,rfl⟩,y,hy,by simp⟩

lemma one_mem_frequent {A : Finset G} (ha : A.Nonempty) {c : ℕ} (hc : 0 < c) :
    1 ∈ frequent A c := by
  obtain ⟨a,am⟩ := ha
  refine mem_filter.mpr ⟨mem_mul.mpr ⟨a⁻¹,mem_inv.mpr ⟨a,am,rfl⟩,a,am,inv_mul_cancel a⟩,?_⟩
  simpa [shifts] using Nat.le_mul_of_pos_left A.card hc

lemma overlap_into_shifts (A : Finset G) (a b : G) :
    ((A.image fun x => a*x⁻¹) ∩ (A.image fun x => b*x⁻¹)).card ≤
      (shifts A (a⁻¹*b)).card := by
  refine card_le_card_of_injOn (fun z => z⁻¹*a) ?_ (fun _ _ _ _ h =>
    inv_injective (mul_right_cancel h))
  intro z hz
  obtain ⟨u,v⟩ := mem_inter.mp hz
  refine mem_filter.mpr ⟨?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    simpa [mul_assoc] using hx
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp v
    simpa [mul_assoc] using hx

/-- Extract enough right translations from small left quotients. -/
theorem card_frequent (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) : A.card ≤ 2*K*(frequent A (2*K)).card := by
  let B := fun a => A.image (fun x => a*x⁻¹)
  have cb (a : G) : (B a).card = A.card :=
    card_image_of_injective _ (fun _ _ h => inv_injective (mul_left_cancel h))
  have sub : ∀ a ∈ A, B a ⊆ A*A⁻¹ := by
    rintro a aa z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mul_mem_mul aa (mem_inv.mpr ⟨x,hx,rfl⟩)
  have cs := (overlap_sq A _ B sub).trans (Nat.mul_le_mul_right _ small)
  simp only [cb,sum_const,Nat.nsmul_eq_mul] at cs
  let D := frequent A (2*K)
  have row (a : G) (aa : a ∈ A) :
      2*K * ∑ b ∈ A, (B a ∩ B b).card ≤ (A.card + 2*K*D.card)*A.card := by
    have bd : (A.filter fun b => a⁻¹*b ∈ D).card ≤ D.card :=
      card_le_card_of_injOn (fun b => a⁻¹*b) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ _ h => mul_left_cancel h)
    rw [mul_sum]
    calc
      _ ≤ ∑ b ∈ A, (A.card + if a⁻¹*b ∈ D then 2*K*A.card else 0) := by
        apply sum_le_sum
        intro b bb
        split
        · have le := (card_le_card (inter_subset_left (s₁ := B a) (s₂ := B b))).trans_eq (cb a)
          exact le_add_left (Nat.mul_le_mul_left _ le)
        · rename_i h
          have hh : 2*K*(shifts A (a⁻¹*b)).card < A.card :=
            lt_of_not_ge (fun e => h (mem_filter.mpr
              ⟨mul_mem_mul (mem_inv.mpr ⟨a,aa,rfl⟩) bb,e⟩))
          rw [add_zero]
          exact (Nat.mul_le_mul_left _ (overlap_into_shifts ..)).trans hh.le
      _ = A.card*A.card + (A.filter fun b => a⁻¹*b ∈ D).card * (2*K*A.card) := by
        rw [sum_add_distrib, ← sum_filter]
        simp
      _ ≤ A.card*A.card + D.card*(2*K*A.card) := Nat.add_le_add_left (Nat.mul_le_mul_right _ bd) _
      _ = _ := by ring
  have allrows : 2*K*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card) ≤
      A.card*((A.card+2*K*D.card)*A.card) := by
    rw [mul_sum]
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum row
  have hn := ha.card_pos
  have key : A.card + A.card ≤ A.card + 2*K*D.card := by
    apply Nat.le_of_mul_le_mul_left (c := A.card^3) _ (by positivity)
    calc
      _ = 2*((A.card*A.card)^2) := by ring
      _ ≤ 2*(K*A.card*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card)) := Nat.mul_le_mul_left _ cs
      _ = A.card*(2*K*(∑ a ∈ A, ∑ b ∈ A, (B a ∩ B b).card)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ allrows).trans_eq (by ring)
  exact Nat.le_of_add_le_add_left key

/-- If every element of R has many representations in a product,
the total number of available pairs bounds its size. -/
lemma pairs_bound (L T R : Finset G) (n c : ℕ)
    (rep : ∀ y ∈ R, n ≤ c * ((L ×ˢ T).filter fun ab => ab.1 * ab.2 = y).card) :
    n*R.card ≤ c*(L.card*T.card) := by
  calc
    _ = ∑ _ ∈ R, n := by simp [mul_comm]
    _ ≤ _ := sum_le_sum rep
    _ = c*((L ×ˢ T).filter fun ab => ab.1 * ab.2 ∈ R).card := by
      rw [← mul_sum, sum_card_fiberwise_eq_card_filter (L ×ˢ T) R (fun ab => ab.1*ab.2)]
    _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le ..).trans_eq (card_product ..))

lemma grow_once (B A : Finset G) (c : ℕ) :
    A.card*(B*frequent A c*A⁻¹).card ≤ c*((B*A⁻¹).card*(A*A⁻¹).card) := by
  apply pairs_bound
  intro y hy
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_mul.mp hy
  obtain ⟨b,hb,d,hd,rfl⟩ := mem_mul.mp hz
  refine (mem_filter.mp hd).2.trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun a => (b*a⁻¹,a*d*t)) ?_ (fun _ _ _ _ e =>
    inv_injective (mul_left_cancel (congrArg Prod.fst e)))
  intro a ha
  obtain ⟨am,ad⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hb (mem_inv.mpr ⟨a,am,rfl⟩),
    mul_mem_mul ad ht⟩, by dsimp; group⟩

def bound (K m : ℕ) := K * (2*K*K)^m

theorem growth (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) (m : ℕ) :
    (A*frequent A (2*K)^m*A⁻¹).card ≤ bound K m*A.card := by
  induction m with
  | zero => simpa [bound] using small
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    apply Nat.le_of_mul_le_mul_left _ ha.card_pos
    refine (grow_once ..).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul ih small)).trans_eq (by
      unfold bound
      rw [pow_succ]
      ring)

theorem right_growth (A : Finset G) (ha : A.Nonempty) {K : ℕ}
    (small : (A*A⁻¹).card ≤ K*A.card) (m : ℕ) :
    (A*frequent A (2*K)^m).card ≤ bound K m*A.card :=
  (card_le_card_mul_right (by simpa using ha : (A⁻¹).Nonempty)).trans (growth A ha small m)

end OrchardRoots.Products
