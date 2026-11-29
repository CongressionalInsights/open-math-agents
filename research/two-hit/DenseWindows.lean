import Mathlib

namespace DenseWindows
open Finset

/-- Reconstructing a sample with at most M possible descriptions gives one
increment with many distinct starts, regardless of how windows were chosen. -/
theorem popular_increment {S I W : Type*} [DecidableEq I] [DecidableEq W]
    (samples : Finset S) (increments : Finset I) (starts : I → Finset W)
    (record : S → I × W) (M : ℕ) (hi : increments.Nonempty)
    (valid : ∀ s ∈ samples, (record s).1 ∈ increments ∧
      (record s).2 ∈ starts (record s).1)
    (recover : ∀ i ∈ increments, ∀ w ∈ starts i,
      (samples.filter (fun s => record s = (i,w))).card ≤ M) :
    ∃ i ∈ increments, samples.card ≤ M * increments.card * (starts i).card := by
  classical
  obtain ⟨i, hi, top⟩ := exists_max_image increments (fun j => (starts j).card) hi
  refine ⟨i, hi, ?_⟩
  let bins := increments.biUnion fun j => (starts j).image fun w => (j,w)
  have cover : ∀ s ∈ samples, record s ∈ bins := by
    intro s hs
    exact mem_biUnion.mpr ⟨_, (valid s hs).1, mem_image.mpr
      ⟨_, (valid s hs).2, Prod.eta _⟩⟩
  have per : ∀ b ∈ bins, (samples.filter fun s => record s = b).card ≤ M := by
    intro b hb
    obtain ⟨j, hj, hw⟩ := mem_biUnion.mp hb
    obtain ⟨w, hwStart, rfl⟩ := mem_image.mp hw
    exact recover j hj w hwStart
  have capacity : bins.card ≤ increments.card * (starts i).card := by
    apply (card_biUnion_le).trans
    calc
      _ ≤ ∑ _j ∈ increments, (starts i).card := sum_le_sum (fun j hj =>
        card_image_le.trans (top j hj))
      _ = _ := by simp
  calc
    samples.card = _ := card_eq_sum_card_fiberwise cover
    _ ≤ ∑ _b ∈ bins, M := sum_le_sum per
    _ = bins.card * M := by simp
    _ ≤ _ := by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
                  Nat.mul_le_mul_right M capacity

/-- The coordinate in the first role after following the p matching out
and the q matching back across an actual shared second-role point. -/
theorem shared_endpoint {G : Type*} [Group G] {a b a' p q : G}
    (hp : a * b = p) (hq : a' * b = q) : a' = (q * p⁻¹) * a := by
  rw [← hp, ← hq]
  group

/-- In particular any closed alternating walk of k two-edge steps must
have length divisible, in two-edge units, by the group element's order. -/
theorem alternating_return {G : Type*} [Group G] (p q a : G) (k : ℕ) :
    (fun x : G => (q * p⁻¹) * x)^[k] a = a ↔ orderOf (q * p⁻¹) ∣ k := by
  have steps (l : ℕ) : (fun x : G => (q * p⁻¹) * x)^[l] a = (q * p⁻¹)^l * a := by
    induction l with
    | zero => simp
    | succ l ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ']
        exact (mul_assoc ..).symm
  rw [steps, orderOf_dvd_iff_pow_eq_one]
  exact mul_eq_right

/-- A length-three walk is encoded by its three edge sums. For a fixed
pair of endpoints the code recovers both internal vertices. Distinct target
sums have disjoint codes. This is the small-sumset step in the paper. -/
theorem walk_sum_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (sums labels : Finset G) (a b : G → G) (walks : G → Finset (G × G))
    (paths : ℕ) (many : ∀ z ∈ sums, paths ≤ (walks z).card)
    (target : ∀ z ∈ sums, a z + b z = z)
    (valid : ∀ z ∈ sums, ∀ w ∈ walks z,
      a z + w.2 ∈ labels ∧ w.1 + w.2 ∈ labels ∧ w.1 + b z ∈ labels) :
    sums.card * paths ≤ labels.card ^ 3 := by
  classical
  let code (z : G) (w : G × G) := (a z + w.2, w.1 + w.2, w.1 + b z)
  let bins (z : G) := (walks z).image (code z)
  have decode (z : G) (hz : z ∈ sums) (w : G × G) :
      (code z w).1 - (code z w).2.1 + (code z w).2.2 = z := by
    change a z + w.2 - (w.1 + w.2) + (w.1 + b z) = z
    calc
      _ = a z + b z := by abel
      _ = z := target z hz
  have per (z : G) : (bins z).card = (walks z).card := by
    apply card_image_of_injective
    intro u v eq
    have hy : a z + u.2 = a z + v.2 := congrArg Prod.fst eq
    have hx : u.1 + b z = v.1 + b z := congrArg (fun t => t.2.2) eq
    exact Prod.ext (add_right_cancel hx) (add_left_cancel hy)
  have dis : (sums : Set G).PairwiseDisjoint bins := by
    intro z hz z' hz' diff
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨u, _, rfl⟩ := mem_image.mp hv
    obtain ⟨w, _, eq⟩ := mem_image.mp hv'
    have same := decode z' hz' w
    rw [eq] at same
    exact diff ((decode z hz u).symm.trans same)
  have cover : sums.biUnion bins ⊆ labels ×ˢ (labels ×ˢ labels) := by
    intro v hv
    obtain ⟨z, hz, hv⟩ := mem_biUnion.mp hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨h₁,h₂,h₃⟩ := valid z hz w hw
    exact mem_product.mpr ⟨h₁,mem_product.mpr ⟨h₂,h₃⟩⟩
  calc
    sums.card * paths = ∑ _z ∈ sums, paths := by simp
    _ ≤ ∑ z ∈ sums, (bins z).card := sum_le_sum (fun z hz => (per z).symm ▸ many z hz)
    _ = (sums.biUnion bins).card := (card_biUnion dis).symm
    _ ≤ _ := by simpa [card_product, pow_succ, Nat.mul_assoc] using card_le_card cover

/-- Gluing the first two consecutive marks of both arithmetic progressions
and identifying mark two with mark three kills their common step,
even in an abelian group with torsion. -/
theorem glued_steps {G : Type*} [AddCommGroup G] {a b d e : G}
    (h₀ : a = b) (h₁ : a + d = b + e) (h₂ : a + 2 • d = b + 3 • e) :
    d = 0 ∧ e = 0 := by
  subst b
  have h := add_left_cancel h₁
  subst e
  have eq := add_left_cancel h₂
  have zero : d = 0 := by
    have hthree : 3 • d = 2 • d + d := succ_nsmul d 2
    rw [hthree] at eq
    exact add_eq_left.mp eq.symm
  exact ⟨zero,zero⟩

#print axioms walk_sum_bound
#print axioms glued_steps
#print axioms popular_increment
#print axioms shared_endpoint
#print axioms alternating_return
end DenseWindows
